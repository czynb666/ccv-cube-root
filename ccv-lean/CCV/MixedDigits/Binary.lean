import CCV.MixedDigits.BinaryLabels

namespace CCV.MixedDigits
open MixedCoefficients MixedStatic
open MixedTensor (start)
open Lift.Mixed (Binary)

namespace BMat

/-- A free basis vector has an extra minus one in the dependent coordinate. -/
def basis (k r : Nat) : BMat (k+1) :=
  ⟨if r % (k+1) = 0 then .one else .zero, fun i =>
    if r % (k+1) = 0 then .zero
    else if i = Fin.last k then .neg .one
    else if i = (Field.A r).probe k then .one else .zero⟩

theorem eval_basis (k j r : Nat) : (basis k r).eval j = mbasis k (r % (k+1)) := by
  have ha : (basis k r).a.eval j = (mbasis k (r % (k+1))).a := by
    simp only [basis, mbasis, load]
    split <;> rfl
  have hz (i : Fin (k+1)) : ((basis k r).z i).eval j = (mbasis k (r % (k+1))).z i := by
    rw [mbasis_z]
    simp only [basis]
    split
    · rfl
    split
    · rfl
    split <;> rfl
  rw [eval, ha, funext hz]

theorem valid_basis (k j r : Nat) : Valid j 1 (basis k r) := by
  constructor
  · simp only [basis]; split <;> constructor
  · intro i
    simp only [basis]
    split
    · exact .zero
    split
    · exact .neg .one
    split <;> constructor

end BMat

variable {k : Nat}

private def atParent (P t a r : Nat) (x : Term (k+1)) : Term (k+1) :=
  if start P k t a ≤ r ∧ r < start P k t a + (k+1) then x else .zero

private theorem eval_atParent (j P t a r : Nat) (x : Term (k+1)) :
    (atParent P t a r x).eval j =
      if start P k t a ≤ r ∧ r < start P k t a + (k+1) then x.eval j else fzero := by
  unfold atParent
  split <;> rfl

private theorem valid_atParent {j h P t a r : Nat} {x : Term (k+1)} (hx : Term.Valid j h x) :
    Term.Valid j h (atParent P t a r x) := by
  unfold atParent
  split
  · exact hx
  · exact .zero

/-- Mask each contribution separately, keeping both even when `a = b`. -/
def binTerm (o : Binary (k+1)) (P t a b c r : Nat) : Term (k+1) :=
  let H := BMat.basis k r
  let Z : BMat (k+1) := .scalar .zero
  .add (atParent P t a r ((BMat.bin o H Z).coord c))
       (atParent P t b r ((BMat.bin o Z H).coord c))

theorem binTerm_eval (o : Binary (k+1)) (j P t i a b c r : Nat) :
    (binTerm o P t a b c r).eval j = (staticRow j P t i c (some (.bin o a b))).A r := by
  simp only [binTerm, Term.eval, eval_atParent, BMat.eval_coord, BMat.eval_bin, BMat.eval_basis,
    BMat.eval_scalar, staticRow, stripInv, row, fparent_mod]

theorem binTerm_valid (hn : 3 ≤ k+1) (o : Binary (k+1)) (j P t a b c r : Nat) :
    Term.Valid j 40 (binTerm o P t a b c r) := by
  have hH : BMat.Valid j 18 (BMat.basis k r) := (BMat.valid_basis k j r).mono (by decide)
  have hZ : BMat.Valid j 18 (n := k+1) (.scalar .zero) := .scalar .zero
  apply Term.Valid.mono (h := 21) _ (by decide)
  exact .add (valid_atParent ((BMat.valid_bin hn o hH hZ).coord c))
             (valid_atParent ((BMat.valid_bin hn o hZ hH).coord c))

#print axioms BMat.raw_det_pos
#print axioms binTerm_eval
#print axioms binTerm_valid

end CCV.MixedDigits
