import CCV.OutCursor.Compare
import CCV.BuildCursor.Arith

namespace CCV.OutCursor
open BuildCursor StageCursor
open MixedOut (cmpB emit checksB)
open MixedOut.Checks (Comparison lanesB)
open Sharing (Build Bus seqB parB pureB)

variable {z i : Nat} {f : Cols} {F : Nat → Bus}

def LaneOK (z i : Nat) {n : Nat} (x : Wire) (X : Fin n → Nat) : Prop :=
  ∀ j : Fin n, wireVal z i x j.val = X j

/-- A probe selects one comparison by quotient. Only the roots at valid
    coordinates are passed to the decoder. -/
private def bank (n s : E) (a : E → Plan E) : Plan Wire := fun b =>
  ⟨n*s, roots s b, fun j => (a (j/s) (b+j/s*s)).emit (j%s)⟩

private theorem bank_models {n s : E} {a : E → Plan E} {S : Nat}
    {p : Fin (val z i n) → Build Nat} (hs : val z i s = S)
    (ha : ∀ j (hj : val z i j < val z i n), Models z i (PinOK z i) (a j) (p ⟨val z i j,hj⟩))
    (hp : ∀ j b, (p j b).size = S ∧ (p j b).out = b + (S-1)) :
    Models z i (LaneOK z i) (bank n s a)
      (seqB (parB (val z i n) S fun j =>
        if hj : j < val z i n then p ⟨j,hj⟩ else pureB 0) fun r =>
          pureB (fun j : Fin (val z i n) => r j.val)) := by
  subst S
  intro b
  refine ⟨rfl, ?_, ?_⟩
  · intro j
    refine (roots_ok s b z i j.val).trans ?_
    simp only [seqB, pureB, parB, dite_eq_left j.isLt]
    exact (hp j _).2.symm
  · intro j r hi hj
    change val z i j < val z i n * val z i s at hj
    have h : 0 < val z i s := by
      cases he : val z i s with
      | zero => simp [he] at hj
      | succ => exact Nat.succ_pos _
    have ht := (Nat.div_lt_iff_lt_mul h).mpr hj
    simp only [seqB, parB, ite_eq_left hj, dite_eq_left ht]
    refine (ha (j/s) ht (b+j/s*s)).gate (j%s) r hi ?_
    rw [(hp _ _).1]
    exact Nat.mod_lt _ h

def lanes (a : Alu) (P n : E) (f : Cols) (xs : E → ExprT 7 × ExprT 7) : Plan Wire :=
  bank n (Layout.cmp P n) fun j => comparison a P n f (xs j)

theorem lanes_models (a : Alu) (P n : E) (hf : ColsOK z i f F)
    {xs : E → ExprT 7 × ExprT 7} {X : Fin (val z i n) → Comparison (val z i n)}
    (hx : ∀ j (hj : val z i j < val z i n), PairOK z i (xs j) (X ⟨val z i j,hj⟩)) :
    Models z i (LaneOK z i) (lanes a P n f xs)
      (lanesB emit (val z i P) (fun j => F j.val) X) :=
  bank_models (p := fun j => cmpB emit (val z i P) (fun t => F t.val) (X j).left (X j).right)
    (Layout.cmp_eq z i P n) (fun j hj => comparison_models a P n hf (hx j hj))
    (fun j => comparison_layout _ _ (X j))

def TestsOK (z i : Nat) {n : Nat} (x : E × Wire × Wire) (X : MixedSchedule.Readout.Tests n Nat) : Prop :=
  PinOK z i x.1 X.bit ∧ LaneOK z i x.2.1 X.p ∧ LaneOK z i x.2.2 X.q

def checks (a : Alu) (P k : E) (f : Cols) : Plan (E × Wire × Wire) :=
  chain (both a P k f) fun b =>
  chain (lanes a P (k+1) f (planeP k)) fun ps =>
  chain (lanes a P (k+1) f (planeQ k)) fun qs => skip (b,ps,qs)

theorem checks_models (a : Alu) (P k : E) (hf : ColsOK z i f F) :
    Models z i (TestsOK z i) (checks a P k f)
      (checksB emit (val z i P) (a := val z i k) (fun j => F j.val)) :=
  (both_models a P k hf).chain fun _ _ hb =>
  (lanes_models a P (k+1) hf (planeP_ok k)).chain fun _ _ hp =>
  (lanes_models a P (k+1) hf (planeQ_ok k)).chain fun _ _ hq =>
    skip_models ⟨hb,hp,hq⟩

#print axioms lanes_models
#print axioms checks_models
end CCV.OutCursor
