import CCV.MixedDigits.UnaryTerms
import CCV.MixedDigits.ControlFields

namespace CCV.MixedDigits.UnaryRow
open IndexExpr MixedStatic MixedCoefficients
open MixedSchedule (pad)
open MixedTensor (start onFlat)
open Control (eqE eval_eqE)
open Control.ShortCode (width eval_width hit eval_hit)

variable {k v : Nat}

/-- Input images are selector labels, possibly out of range in an inactive branch. -/
def clip (k x : Nat) := if x < k+1 then x else 0

def maskTag (k w t a c r x y : Nat) : Nat :=
  if start w k t a ≤ r ∧ r < start w k t a + (k+1) then permTag k r c x y else 0

theorem maskTag_eq (w t a c r : Nat) (f : Fin (k+1) → Fin (k+1)) :
    tagTerm (maskTag k w t a c r (f ((Field.A r).probe k)).val (f (Fin.last k)).val) =
      unTerm (.perm f) w t a c r := by
  unfold unTerm maskTag
  split <;> rfl

/-- `u` is the local row within the record. A permutation emits just row zero. -/
def selectTag (P k p r a x y u : Nat) : Nat :=
  if u = 0 then onFlat (pad P) k (fun t _ c =>
    maskTag k (pad P) t a c r (clip k x) (clip k y)) p else 0

def tagE (k r c x y : Expr v) : Expr v :=
  eqE (r % (k+1)) 0 (eqE c 0 1 0) (.iteLt c (k+1)
    (eqE c (x+1) (eqE c (y+1) 0 1) (eqE c (y+1) 2 0)) 0)

theorem eval_tagE (k r c x y : Expr v) (L : Nat) (s : Registers.Bank v) :
    (tagE k r c x y).eval L s =
      permTag (k.eval L s) (r.eval L s) (c.eval L s) (x.eval L s) (y.eval L s) := by
  simp only [tagE, eval_eqE, Expr.eval]
  rfl

def maskE (k w t a c r x y : Expr v) : Expr v :=
  .iteLt (hit w (k+1) t a r) 1 0 (tagE k r c x y)

theorem eval_maskE (k w t a c r x y : Expr v) (L : Nat) (s : Registers.Bank v) :
    (maskE k w t a c r x y).eval L s =
      maskTag (k.eval L s) (w.eval L s) (t.eval L s) (a.eval L s)
        (c.eval L s) (r.eval L s) (x.eval L s) (y.eval L s) := by
  rw [maskE, Expr.eval, eval_hit, eval_tagE, maskTag, start]
  dsimp only
  rw [show (k+1).eval L s = k.eval L s + 1 from rfl]
  split <;> rfl

def selectE (P k p r a x y u : Expr v) : Expr v :=
  let w := width P
  let n := k+1
  let t := p / (w*n)
  let c := p % (w*n) % n
  eqE u 0 (maskE k w t a c r (.iteLt x n x 0) (.iteLt y n y 0)) 0

theorem eval_selectE (P k p r a x y u : Expr v) (L : Nat) (s : Registers.Bank v) :
    (selectE P k p r a x y u).eval L s = selectTag (P.eval L s) (k.eval L s)
      (p.eval L s) (r.eval L s) (a.eval L s) (x.eval L s) (y.eval L s) (u.eval L s) := by
  have base : ((width P * (k+1)).eval L s) = pad (P.eval L s) * (k.eval L s + 1) := by
    change (width P).eval L s * (k.eval L s + 1) = _
    rw [eval_width]
  have order : (p / (width P * (k+1))).eval L s =
      p.eval L s / (pad (P.eval L s) * (k.eval L s + 1)) := congrArg (p.eval L s / ·) base
  have coord : (p % (width P * (k+1)) % (k+1)).eval L s =
      p.eval L s % (pad (P.eval L s) * (k.eval L s + 1)) % (k.eval L s + 1) :=
    congrArg (fun b => p.eval L s % b % (k.eval L s + 1)) base
  simp only [selectE, eval_eqE, eval_maskE, eval_width, order, coord]
  rfl

private theorem digit_one (B l : Nat) (den : Bool) : digit B fone den l = decide (l = 0) := by
  change digit B (fnat 1) den l = _
  rw [Control.digit_nat]
  cases l <;> simp [Nat.testBit_succ]

private theorem digit_neg_one (B l : Nat) :
    digit B (fneg fone) false l = decide (l < B+2) := by
  change (BitVec.ofInt (B+2) (-1)).getLsbD l = _
  rw [BitVec.ofInt_neg]
  change (-(BitVec.ofNat (B+2) 1)).getLsbD l = _
  rw [BitVec.neg_one_eq_allOnes, BitVec.getLsbD_allOnes]

/-- Every live bit of the numerator of minus one is set. -/
def tagBit (b d l : Expr v) : Expr v :=
  let lo := eqE l 0 1 0
  .iteLt d 1 (eqE b 1 lo (eqE b 2 1 0)) lo

theorem eval_tagBit (n j B : Nat) (b d l : Expr v) (L : Nat) (s : Registers.Bank v)
    {den : Bool} (hd : d.eval L s = den.toNat) (hl : l.eval L s < B+2) :
    (tagBit b d l).eval L s =
      (digit B ((tagTerm (n := n) (b.eval L s)).eval j) den (l.eval L s)).toNat := by
  have lo : (eqE l 0 1 0).eval L s = (decide (l.eval L s = 0)).toNat := by
    rw [eval_eqE]; by_cases e : l.eval L s = 0 <;> simp [Expr.eval, e]
  rw [tagBit, Expr.eval, hd, lo, show (1 : Expr v).eval L s = 1 from rfl]
  cases den with
  | true =>
    rw [ite_eq_right (by decide), ← digit_one B _ true]
    unfold tagTerm
    split
    · rfl
    split <;> rfl
  | false =>
    rw [ite_eq_left (by decide), eval_eqE, lo, eval_eqE]
    change (if b.eval L s = 1 then _ else if b.eval L s = 2 then 1 else 0) = _
    unfold tagTerm
    split
    · rw [Term.eval, digit_one]
    split
    · rw [Term.eval, Term.eval, digit_neg_one, decide_eq_true hl]; rfl
    · change 0 = (digit _ (fnat 0) _ _).toNat
      rw [Control.digit_nat]
      simp

#print axioms eval_selectE
#print axioms eval_tagBit

end CCV.MixedDigits.UnaryRow
