import CCV.MixedDigits.Base
import CCV.MixedDigits.ControlMachine
import CCV.MuxCursor.Bit
import CCV.MixedStatic.Budget

namespace CCV.MixedDigits.Control
open Registers IndexExpr Replay MixedCoefficients MixedStatic
open MixedBridge (precision)
open MixedInput (inputs)

variable {v L r n l B : Nat} {s : Bank v}

/-- The scanner visits `n` positions, irrespective of the requested bit number. -/
theorem divisor_le (n l : Expr v) (L : Nat) (s : Bank v) :
    (TreeCursor.Twig.place n l).eval L s ≤ n.eval L s + 1 := by
  rw [TreeCursor.Twig.eval_place]
  exact Nat.min_le_left ..

theorem eval_bit (n l : Expr v) (L : Nat) (s : Bank v) :
    (TreeCursor.Twig.digit n l).eval L s = ((n.eval L s).testBit (l.eval L s)).toNat := by
  rw [TreeCursor.Twig.eval_digit, MuxCursor.Bit.digit_testBit]

/-- A one-word query when the parameter is the dimension itself. -/
def rawBit := asLit (TreeCursor.Twig.digit .param Expr.idNo)

theorem rawBit_exec (hl : l < (n+2)^r) :
    Executes rawBit r n l (.lit (n.testBit l)) := by
  have h := execute rawBit hl
  rw [rawBit, asLit, GateExpr.eval, eval_bit] at h
  change Executes rawBit r n l
    (if (n.testBit l).toNat < 1 then .lit false else .lit true) at h
  cases he : n.testBit l <;> rw [he] at h <;> exact h

theorem digit_nat (B n : Nat) (den : Bool) (l : Nat) :
    MixedStatic.digit B (fnat n) den l =
      (decide (l < B+2) && (if den then 1 else n).testBit l) := by
  cases den with
  | false =>
    change (BitVec.ofInt (B+2) (n : Int)).toNat.testBit l =
      (decide (l < B+2) && n.testBit l)
    rw [BitVec.toNat_ofInt, ← Int.natCast_emod, Int.toNat_natCast, Nat.testBit_mod_two_pow]
  | true =>
    change (BitVec.ofNat (B+2) 1).toNat.testBit l = (decide (l < B+2) && (1 : Nat).testBit l)
    rw [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow]

/-- Short expression for either port of a nonnegative integer leaf. -/
def natDigit (B n den l : Expr v) : Expr v :=
  .iteLt l (B+2) (TreeCursor.Twig.digit (.iteLt den 1 n 1) l) 0

theorem eval_natDigit (B n d l : Expr v) (L : Nat) (s : Bank v) {den : Bool}
    (hd : d.eval L s = den.toNat) :
    (natDigit B n d l).eval L s =
      (MixedStatic.digit (B.eval L s) (fnat (n.eval L s)) den (l.eval L s)).toNat := by
  rw [natDigit, Expr.eval, eval_bit, digit_nat]
  change (if l.eval L s < B.eval L s + 2 then
    ((if d.eval L s < 1 then n.eval L s else 1).testBit (l.eval L s)).toNat else 0) = _
  cases den <;> by_cases hl : l.eval L s < B.eval L s + 2 <;> simp [hd, hl]

def empty : Bank 0 := Fin.elim0
theorem short_empty (r L : Nat) : Short r L empty := fun i => Fin.elim0 i

def dimArgs (n B : Nat) (den : Bool) (l : Nat) : Bank 4 :=
  push n (push B (push den.toNat (push l empty)))

def dimBit : Expr 4 := natDigit (.var 1) (.var 0) (.var 2) (.var 3)

theorem dim_exec (den : Bool) (j : Nat) (hn : n < (L+2)^r) (hB : B < (L+2)^r)
    (hl : l < (L+2)^r) (hr : 0 < r) :
    Emits r dimBit L (dimArgs n B den l)
      (MixedStatic.digit B ((Term.dim : Term n).eval j) den l) := by
  have hd : den.toNat < (L+2)^r := Nat.lt_of_lt_of_le (by cases den <;> simp <;> omega :
    den.toNat < L+2) (Nat.le_self_pow (Nat.ne_of_gt hr) _)
  apply emits _ (((((short_empty r L).push hl).push hd).push hB).push hn)
  exact eval_natDigit (.var 1) (.var 0) (.var 2) (.var 3) L (dimArgs n B den l) (den := den) rfl

/-- One fixed exponent for the whole nonempty static table, including both guard bits.
    At zero records the static table uses `emptyTableB` and needs no dimension. -/
theorem dim_uniform : ∃ r, ∀ m P k j den l, 0 < P → l < precision P k + 2 →
    Emits r dimBit (inputs m P (k+1)) (dimArgs (k+1) (precision P k) den l)
      (MixedStatic.digit (precision P k) ((Term.dim : Term (k+1)).eval j) den l) := by
  obtain ⟨c,hc⟩ := MixedBridge.shape_bound
  refine ⟨c+1, ?_⟩
  intro m P k j den l hp hl
  let L := inputs m P (k+1)
  have hs : m + P + (k+1) ≤ L := (MixedSchedule.Bounds.nonempty m (k+1) hp).1
  have hb := hc P k L (by omega) (by omega)
  have hz : precision P k + 2 ≤ (L+2)^(c+1) := Nat.le_trans
    (by unfold MixedBridge.shape at hb; omega : precision P k + 2 ≤ (L+2)^c)
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ c))
  exact dim_exec den j (Nat.lt_of_lt_of_le (by omega : k+1 < L+2)
    (Nat.le_self_pow (Nat.succ_ne_zero c) _)) (by change precision P k < (L+2)^(c+1); omega)
    (Nat.lt_of_lt_of_le hl hz) (Nat.succ_pos c)

#print axioms divisor_le
#print axioms rawBit_exec
#print axioms digit_nat
#print axioms eval_natDigit
#print axioms dim_exec
#print axioms dim_uniform

end CCV.MixedDigits.Control
