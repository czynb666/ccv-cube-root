import CCV.MixedDigits.Common

namespace CCV.MixedDigits.Term
open MixedCoefficients MixedSeries MixedBridge Sharing
variable {n j h B : Nat} {x : Term n}

/-- At most one n-term sum or binary cross-addition per level. -/
def limit (n j : Nat) : Nat → Nat
  | 0 => n + 4*j
  | h+1 => let b := limit n j h; b + b + 1 + (b+1)*n

theorem limit_poly {n j : Nat → Nat} (hn : Poly n) (hj : Poly j) (h : Nat) :
    Poly fun l => limit (n l) (j l) h := by
  induction h with
  | zero => exact hn.add ((Poly.const 4).mul hj)
  | succ _ ih => exact ((ih.add ih).add (Poly.const 1)).add ((ih.add (Poly.const 1)).mul hn)

theorem limit_step (n j h : Nat) : limit n j h ≤ limit n j (h+1) := by
  rw [limit]; omega

theorem limit_base (n j h : Nat) : n + 4*j ≤ limit n j h := by
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih => exact Nat.le_trans ih (limit_step n j h)

private def value (j : Nat) : Term n → Rat
  | .zero => 0
  | .one => 1
  | .dim => n
  | .scale => Slots.Mix.scale j
  | .neg a => - value j a
  | .inv a => (value j a)⁻¹
  | .add a b => value j a + value j b
  | .mul a b => value j a * value j b
  | .sum f => Four.sum fun i => value j (f i)

private theorem Valid.good (hx : Valid j h x) : Good (limit n j h) (x.eval j) (value j x) := by
  induction hx with
  | zero => exact Good.zero _
  | one => exact Good.one _
  | @dim h => exact (Good.nat n).mono (Nat.le_trans (Nat.le_add_right ..) (limit_base n j h))
  | @scale h => exact (good_scale j).mono (Nat.le_trans (Nat.le_add_left ..) (limit_base n j h))
  | neg _ ih => exact ih.neg.mono (limit_step ..)
  | inv _ _ ih => exact ih.inv.mono (limit_step ..)
  | add _ _ ih ik => exact (ih.add ik).mono (Nat.le_add_right ..)
  | mul _ _ ih ik => exact (ih.mul ik).mono (by rw [limit]; omega)
  | sum _ ih => exact (good_sum ih).mono (Nat.le_add_left ..)

theorem Valid.small (hx : Valid j h x) (hb : limit n j h ≤ B) : ShortEntry B (x.eval j) :=
  (hx.good.mono hb).small

#print axioms Valid.small
#print axioms limit_poly
end CCV.MixedDigits.Term
