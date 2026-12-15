import CCV.DivCursor.PickCore
import CCV.BuildCursor.Tree
import CCV.BuildCursor.LeafTemplate
import CCV.StageCursor.Operators

namespace CCV.DivCursor
open BuildCursor StageCursor IndexExpr
open Sharing (chooseN divPickB divPickB_size divPickN slots)

private def pickWidth (t : E) : E := t * .lit (slots 3)

private def pickResult (t n stop : E) (alias : Wire) : Wire :=
  switch n 2 alias (Leaf.laneOut 3 (stop-pickWidth t).wk (.var 0))

private theorem pickResult_ok {z i : Nat} (t n stop : E) {x X} (hx : BusOK z i x X) :
    BusOK z i (pickResult t n stop x)
      (Post.result (val z i n) (chooseN (val z i t)) (val z i stop) pickRoot X) := by
  refine switch_ok n 2 hx (Y := pickRoot (val z i stop - chooseN (val z i t))) ?_
  intro j
  change Sharing.root (wireVal z i (stop-pickWidth t).wk j + j*slots 3) 3 = _
  rw [wk]
  rfl

-- The high child is emitted first. Its lowest logical leaf is also the test index.
private def pickCell (a : Alu) (t K lo : E) (test : Wire) (f : Cols) (b j u l : E) : Block Wire :=
  let m := pickWidth t
  let start := b + j*m
  let mid := lo + (K-l-u)
  let hi := pickResult t u (start-(u-1)*m) (f mid)
  let bot := pickResult t u start (f (lo + (K-l-2*u)))
  a.choose t (read test mid) hi bot start

/-- `K` is the padded leaf count. One postorder lookup selects the mux for a query. -/
def pick (a : Alu) (t K lo : E) (test : Wire) (f : Cols) : Plan Wire := fun b =>
  let m := pickWidth t
  let size := (K-1)*m
  ⟨size, pickResult t K (b+size) (f lo), fun q =>
    let j := q/m
    (pickCell a t K lo test f b j (Post.half K j) (Post.first K j)).emit (q%m)⟩

private theorem pickCell_gate (law : PickLaw) (a : Alu) {z i k r : Nat} {K : E} (t lo : E)
    {test Test f F} (hK : val z i K = 2^k) (ht : BusOK z i test Test) (hf : ColsOK z i f F)
    (b j u l q : E) (hi : i < (z+2)^r)
    (hit : Post.Hit (2^k) (val z i j) (val z i u) (val z i l))
    (hq : val z i q < chooseN (val z i t)) :
    ((pickCell a t K lo test f b j u l).emit q r).Spec z i
      ((divPickB (val z i t) Test F k (val z i lo) (val z i b)).gate
        (val z i j * chooseN (val z i t) + val z i q)) := by
  rw [law.gate hit hq, ← hK]
  let start := b + j*pickWidth t
  let mid := lo + (K-l-u)
  have hx := pickResult_ok t u (start-(u-1)*pickWidth t) (hf mid)
  have hy := pickResult_ok t u start (hf (lo + (K-l-2*u)))
  have gate := (a.choose_models t (read test mid) hx hy start).gate q r hi hq
  rw [ht.read] at gate
  exact gate

theorem pick_models (law : PickLaw) (a : Alu) {z i k : Nat} {K : E} (t lo : E)
    {test Test f F} (hK : val z i K = 2^k) (ht : BusOK z i test Test) (hf : ColsOK z i f F) :
    Models z i (BusOK z i) (pick a t K lo test f) (divPickB (val z i t) Test F k (val z i lo)) := by
  intro b
  have size : val z i ((K-1)*pickWidth t) = divPickN (val z i t) k := by
    change (val z i K-1)*chooseN (val z i t) = _
    rw [hK]; rfl
  refine ⟨size.trans (divPickB_size ..).symm, ?_, ?_⟩
  · rw [law.out, ← size, ← hK]
    exact pickResult_ok t K (b+(K-1)*pickWidth t) (hf lo)
  · intro q r hi hq
    rw [divPickB_size] at hq
    obtain ⟨hj, hm, _, _⟩ := Sharing.parB_decode (k := 2^k-1) (n := chooseN (val z i t))
      0 (fun _ => Sharing.pureB ()) hq
    let m := pickWidth t
    let j := q/m
    have hits : ∃ u l, Post.Hit (val z i K) (val z i j) u l := by
      rw [hK]; exact Post.hit_exists hj
    have hit := Post.locate K j z (arg i) hits
    change Post.Hit (val z i K) _ _ _ at hit
    rw [hK] at hit
    have gate := pickCell_gate law a t lo hK ht hf b j (Post.half K j) (Post.first K j)
      (q%m) hi hit hm
    have eq : val z i j * chooseN (val z i t) + val z i (q%m) = val z i q := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod ..
    rw [eq] at gate
    exact gate

#print axioms pickCell_gate
#print axioms pick_models

end CCV.DivCursor
