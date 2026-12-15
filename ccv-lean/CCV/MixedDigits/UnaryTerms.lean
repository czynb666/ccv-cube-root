import CCV.MixedDigits.UnaryPerm
import CCV.MixedDigits.Binary

namespace CCV.MixedDigits
open Lift.Mixed (Linear)
open MixedCoefficients MixedStatic
open MixedTensor (start)

variable {k : Nat}

namespace UnaryRow
open BMat (basis eval_basis valid_basis)

def cell (o : Linear (k+1)) (c r : Nat) : Term (k+1) :=
  let H := basis k r
  match o with
  | .dual => (BMat.scl .sigma H.hat).coord c
  | .perm f => tagTerm (permTag k r c (f ((Field.A r).probe k)).val (f (Fin.last k)).val)
  | .ellP i => (BMat.scalar (.add H.a (.dot (.normal i) H.z))).coord c
  | .scaledQ i => (BMat.scl (.inv .sigma)
      (BMat.scalar (.sub H.a (.dot (.normal i) H.z)))).coord c

theorem eval_cell (o : Linear (k+1)) (j c r : Nat) :
    (cell o c r).eval j = mcoord (mun o (mbasis k (r % (k+1)))) c := by
  cases o with
  | perm f => exact eval_permTag f j c r
  | dual | ellP | scaledQ =>
    rw [← eval_basis k j r]
    simp only [cell, BMat.eval_coord, BMat.eval_scl, BMat.eval_scalar, Term.sub,
      Term.eval_dot, Term.eval_sigma, Term.eval, Term.eval_normal, mun, fsub] <;> rfl

theorem valid_cell (hn : 3 ≤ k+1) (o : Linear (k+1)) (j c r : Nat) :
    Term.Valid j 12 (cell o c r) := by
  have hb := valid_basis k j r
  have hs := Term.valid_sigma hn j
  have hd (i : Fin (k+1)) : Term.Valid j 9 (.dot (.normal i) (basis k r).z) :=
    Term.valid_dot hn (Term.valid_normal j i) (hb.mono (H := 4) (by decide)).z
  cases o with
  | dual => exact (((hb.hat.mono (by decide)).scl hs).coord c).mono (by decide)
  | perm f => exact (valid_tagTerm _ j).mono (by decide)
  | ellP i =>
    exact ((BMat.Valid.scalar (.add (hb.a.mono (by decide)) (hd i))).coord c).mono (by decide)
  | scaledQ i =>
    have hi : Term.Valid j 6 (.inv (.sigma (n := k+1))) :=
      .inv hs (by rw [Term.eval_sigma]; exact Term.sigma_pos hn)
    exact ((BMat.Valid.scalar (.add (hb.a.mono (by decide)) (.neg (hd i)))).scl
      (hi.mono (by decide))).coord c

end UnaryRow

def unTerm (o : Linear (k+1)) (P t a c r : Nat) : Term (k+1) :=
  if start P k t a ≤ r ∧ r < start P k t a + (k+1) then UnaryRow.cell o c r else .zero

theorem unTerm_eval (o : Linear (k+1)) (j P t i a c r : Nat) :
    (unTerm o P t a c r).eval j = (staticRow j P t i c (some (.un (.lin o) a))).A r := by
  simp only [unTerm, staticRow, stripInv, row, fparent_mod]
  split
  · exact UnaryRow.eval_cell o j c r
  · rfl

theorem unTerm_valid (hn : 3 ≤ k+1) (o : Linear (k+1)) (j P t a c r : Nat) :
    Term.Valid j 24 (unTerm o P t a c r) := by
  unfold unTerm
  split
  · exact (UnaryRow.valid_cell hn o j c r).mono (by decide)
  · exact .zero

theorem unTerm_perm (P t a c r : Nat) (f g : Fin (k+1) → Fin (k+1))
    (hx : f ((Field.A r).probe k) = g ((Field.A r).probe k))
    (hy : f (Fin.last k) = g (Fin.last k)) :
    unTerm (.perm f) P t a c r = unTerm (.perm g) P t a c r := by
  simp only [unTerm, UnaryRow.cell, hx, hy]

#print axioms UnaryRow.valid_cell
#print axioms unTerm_eval
#print axioms unTerm_valid
#print axioms unTerm_perm

end CCV.MixedDigits
