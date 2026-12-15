import CCV.MixedDigits.UnaryControl
import CCV.MixedDigits.Dictionary

namespace CCV.MixedDigits.UnaryRow
open MixedStatic MixedTensor Dictionary
open Encoding.Extra.Mixed (Record)
open MixedBridge (precision)

variable {k : Nat}

theorem selectTag_query (P j p r a x y : Nat) (den : Bool) (l : Nat)
    (f : Fin (k+1) → Fin (k+1))
    (h : r % (k+1) ≠ 0 → (f ((Field.A r).probe k)).val = clip k x ∧
      (f (Fin.last k)).val = clip k y) :
    digit (precision P k) ((tagTerm (n := k+1) (selectTag P k p r a x y 0)).eval j) den l =
      query P k j p (.A r) den l (some (.un (.lin (.perm f)) a)) := by
  simp only [selectTag, ite_true, onFlat, query, rowTest, Field.pick, ← unTerm_eval,
    ← maskTag_eq]
  by_cases hz : r % (k+1) = 0
  · simp only [maskTag, permTag, ite_eq_left hz]
  · rw [(h hz).1, (h hz).2]

private def repr (k r x y : Nat) (i : Fin (k+1)) : Fin (k+1) :=
  let w := if i = (Field.A r).probe k then x else if i = Fin.last k then y else 0
  if h : w < k+1 then ⟨w, h⟩ else 0

private theorem repr_images (r x y : Nat) (hz : r % (k+1) ≠ 0) :
    (repr k r x y ((Field.A r).probe k)).val = clip k x ∧
      (repr k r x y (Fin.last k)).val = clip k y := by
  simp only [repr, ite_eq_right (Ne.symm (probe_ne_last hz)), ite_true, clip]
  constructor <;> split <;> rfl

/-- The optional parent defaults to row zero, and all nonzero slots are empty.
    Neither image word needs to encode a valid atom. -/
theorem selectTag_candidate (P j p r u x y : Nat) (den : Bool) (l : Nat)
    (q : Record (k+1)) (b : Bool) (z : Nat) (a a' : Option Nat) (ht : q.tag = 12) :
    digit (precision P k) ((tagTerm (n := k+1)
      (selectTag P k p r (a.getD 0) x y u)).eval j) den l =
      query P k j p (.A r) den l (candidate ((Field.A r).probe k) (Fin.last k) u q x y b z a a') := by
  have he : candidate ((Field.A r).probe k) (Fin.last k) u q x y b z a a' =
      if u = 0 then some (.un (.lin (.perm (repr k r x y))) (a.getD 0)) else none := by
    cases u <;> simp [candidate, ht, Model.Gate.refs, Lift.Mixed.emit, MixedInput.Local.block,
      MixedInput.Local.one, MixedInput.Local.fragment] <;> rfl
  rw [he]
  cases u with
  | zero => exact selectTag_query _ _ _ _ _ _ _ _ _ _ (repr_images r x y)
  | succ => rfl

theorem selectTag_lookup (P j p r u x y : Nat) (den : Bool) (l : Nat)
    (q : Record (k+1)) (b : Bool) (z : Nat) (a a' : Option Nat) (ht : q.tag = 12) :
    digit (precision P k) ((tagTerm (n := k+1)
      (selectTag P k p r (a.getD 0) x y u)).eval j) den l =
      MixedProbe.lookup ((Field.A r).probe k) (Fin.last k)
        (query P k j p (.A r) den l) u q x y b z a a' := by
  rw [← candidate_eq]
  exact selectTag_candidate P j p r u x y den l q b z a a' ht

def keyTag (P k p r R w : Nat) : Nat :=
  let g := pop R w
  selectTag P k p r (g 10 - 1) (g 6) (g 7) (g 0)

theorem keyTag_recover (P k j p r R w : Nat) (den : Bool) (l : Nat)
    (ht : pop R w 1 = 12) :
    digit (precision P k) ((tagTerm (n := k+1) (keyTag P k p r R w)).eval j) den l =
      query P k j p (.A r) den l (recover ((Field.A r).probe k) (Fin.last k) R w) := by
  have decode (i : Nat) : i - 1 = (decodeOp i).getD 0 := by cases i <;> rfl
  simp only [keyTag, decode, recover]
  exact selectTag_candidate _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht

#print axioms selectTag_lookup
#print axioms keyTag_recover

end CCV.MixedDigits.UnaryRow
