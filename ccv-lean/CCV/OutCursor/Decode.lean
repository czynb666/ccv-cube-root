import CCV.OutCursor.DecodeRow
import CCV.IndexExpr.Formula
import CCV.RowCursor.Code

namespace CCV.OutCursor
open BuildCursor IndexExpr MixedSchedule
open Sharing (Bus slot slots slots_pos)
open Generator.Template (rename)
open Encoding.Circuit (clip)

private def decodeCells (n : E) : E :=
  (((Level.ceil (.ofExpr n)).twice.plus (.fixed 8)).slots).term

private theorem decodeCells_eq (n : E) (z i : Nat) :
    val z i (decodeCells n) = slots (MixedOut.rowH (val z i n)) :=
  (((Level.ceil (.ofExpr n)).twice.plus (.fixed 8)).slots).spec z (arg i)

-- A strict cut for the physical addresses, independent of the patch base.
private def decodeLimit (n s t bit : E) (ps qs : Wire) : E :=
  s + t + bit + .sum n ps + .sum n qs + 1

private theorem le_total (f : Nat → Nat) {j m : Nat} (hj : j < m) : f j ≤ total f m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [total]
    by_cases h : j = m
    · subst j; exact Nat.le_add_left ..
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

variable {z i : Nat} {n s t bit : E} {ps qs : Wire} {r : Readout.Tests (val z i n) Nat}

private theorem pins_lt (s t : E) (hb : val z i bit = r.bit)
    (hp : ∀ j : Fin (val z i n), wireVal z i ps j.val = r.p j)
    (hq : ∀ j : Fin (val z i n), wireVal z i qs j.val = r.q j) (k : Nat) :
    Decode.pins (val z i s) (val z i t) r k < val z i (decodeLimit n s t bit ps qs) := by
  change _ < val z i s + val z i t + val z i bit + total (wireVal z i ps) (val z i n) +
    total (wireVal z i qs) (val z i n) + 1
  rw [hb]
  match k with
  | 0 => rw [Decode.pins]; omega
  | 1 => rw [Decode.pins]; omega
  | 2 => rw [Decode.pins]; omega
  | j+3 =>
    rw [Decode.pins]
    split
    next h =>
      rw [← hp ⟨j,h⟩]
      exact Nat.lt_of_le_of_lt (le_total (wireVal z i ps) h) (by omega)
    split
    next h =>
      rw [← hq ⟨_,h⟩]
      exact Nat.lt_of_le_of_lt (le_total (wireVal z i qs) h) (by omega)
    omega

private theorem direct_slot {a : Bus} {limit : Nat} (ha : ∀ k, a k < limit)
    (h : Nat) (e : Words.Expr) :
    slot id h (clip limit (rename a e)) = slot a h e := by
  induction h generalizing e with
  | zero =>
    funext b
    cases e <;> simp only [rename, clip, ha, ite_true, slot, id_eq]
  | succ h ih =>
    funext b
    cases e <;> simp only [rename, clip, ha, ite_true, slot, id_eq, ih]

-- A height-zero layout has identity wiring. Only the cut has to cover the pins.
private theorem direct_spec (u : RowCursor.Term 1) (limit cells b j : E) {h d : Nat}
    {a : Bus} {e : Words.Expr} (hu : u.eval z (arg i) = rename a e)
    (ha : ∀ k, a k < val z i limit) (hc : val z i cells = slots h) (hi : i < (z+2)^d) :
    (u.code 0 1 limit cells b j d).Spec z i (slot a h e (val z i b) (val z i j)) := by
  let L : Sharing.Layers := ⟨0, 0, 0, fun _ _ => .lit false⟩
  have hw : L.wire L.inputs id = id := by
    funext k
    simp [L, Sharing.Layers.wire, Sharing.root, slots]
  have spec := u.spec 0 1 limit cells b j d L hi rfl rfl hc
  rw [hw, hu, direct_slot ha] at spec
  exact spec

private def directRows (width cells limit : E) (f : E → RowCursor.Term 1) : Plan Unit := fun b =>
  ⟨width*cells, (), fun j =>
    let c := j/cells
    (f c).code 0 1 limit cells (b+c*cells) (j%cells)⟩

private theorem directRows_models {A : Type} {p : Sharing.Build A} {a : Bus} {e : Words.Word}
    {width cells limit : E} {h : Nat} {f : E → RowCursor.Term 1}
    (hs : val z i cells = slots h) (ha : ∀ k, a k < val z i limit)
    (hf : ∀ c, val z i c < val z i width → (f c).eval z (arg i) = rename a (e (val z i c)))
    (size : ∀ b, (p b).size = val z i width * slots h)
    (gate : ∀ b j, j < val z i width * slots h →
      (p b).gate j = (Sharing.patches (val z i width) h e a b).gate j) :
    Models z i (fun _ _ => True) (directRows width cells limit f) p := by
  intro b
  refine ⟨(congrArg (val z i width * ·) hs).trans (size _).symm, trivial, ?_⟩
  intro j d hi hj
  rw [size] at hj
  have hc : val z i (j/cells) < val z i width := by
    change val z i j / val z i cells < _
    rw [hs]
    exact (Nat.div_lt_iff_lt_mul (slots_pos _)).mpr hj
  rw [gate _ _ hj]
  simp only [Sharing.patches, Sharing.parB, Sharing.patch, ← hs]
  exact direct_spec (f (j/cells)) limit cells (b+j/cells*cells) (j%cells) (hf _ hc) ha hs hi

/-- One symbolic column and one in-column query, with no port table output. -/
def decode (n s t bit : E) (ps qs : Wire) : Plan Unit :=
  directRows (n+7) (decodeCells n) (decodeLimit n s t bit ps qs) (Decode.row n s t bit ps qs)

theorem decode_models (hb : val z i bit = r.bit)
    (hp : ∀ j : Fin (val z i n), wireVal z i ps j.val = r.p j)
    (hq : ∀ j : Fin (val z i n), wireVal z i qs j.val = r.q j) :
    Models z i (fun _ _ => True) (decode n s t bit ps qs)
      (MixedOut.decodeB (val z i s) (val z i t) r) :=
  directRows_models (width := n+7) (f := Decode.row n s t bit ps qs)
    (e := Decode.body (val z i n)) (decodeCells_eq n z i) (pins_lt s t hb hp hq)
    (fun c => Decode.eval_row s t c hb hp hq) (MixedOut.decode_size _ _ r) (Decode.gate _ _ r)

#print axioms decode_models

end CCV.OutCursor
