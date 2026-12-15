import CCV.Slots.Initial

namespace CCV.Slots.Mix

open CCV.Ball CCV.Spin CCV.Lift CCV.Model
open CCV.Spin.Coordinates (Data decode)

variable {m h L g j ell p : Nat} {rs : List (Node (m+1))} {hn : 3 ≤ m+1}

/-- Stored values depend only on the rounded coordinates of the previous
    iteration. In particular, no `ends` or exact large-scale value is an input. -/
def iterate (hn : 3 ≤ m+1) (rs : List (Node (m+1))) (L g : Nat) : Nat → Nat → Data m
  | 0 => initial hn rs g
  | k+1 => advance hn (scale k) rs (iterate hn rs L g k) L g

def spent (m g h j : Nat) := (↑(j+1) : Rat) * charge m g (2^(h+2))

structure Schedule (hn : 3 ≤ m+1) (rs : List (Node (m+1))) (L g h : Nat) : Prop where
  topo : Topo rs
  valid : Legal rs
  unit : Spectra hn 1 rs 4
  grid : 0 < g
  prec : Precision rs.length (m+1) h (L+1) (2^(h+2)) (1/(g : Rat))

namespace Schedule

theorem dyadic (ht : Topo rs) (hv : Legal rs) (hx : Spectra hn 1 rs 4)
    (hel : rs.length+(m+1)+h+8 ≤ 2^ell) (hp : 8*(h+ell+4) ≤ p) (hL : p ≤ L+1) :
    Schedule hn rs L (2^p) h := by
  refine ⟨ht,hv,hx,Nat.two_pow_pos _,?_⟩
  simpa only [Rat.natCast_pow, Rat.natCast_ofNat] using precision hel hp hL

variable (H : Schedule hn rs L g h)

include H

theorem budget (hj : j ≤ h) : Budget rs.length L m g (2^(h+2)) (spent m g h j) := by
  have hc : 0 ≤ charge m g (2^(h+2)) := by
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
      (Rat.pow_nonneg (Rat.le_of_lt (Rat.pow_pos (by decide))))) (Rat.le_of_lt H.prec.positive)
  exact Budget.of_precision (by omega) H.grid H.prec (Rat.mul_nonneg Rat.natCast_nonneg hc)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.succ_le_succ hj)) hc)

theorem stage (hj : j ≤ h) :
    Stage hn (scale j) rs (iterate hn rs L g j) L g (2^(h+2)) (spent m g h j) := by
  induction j with
  | zero =>
    have hx := spectra_at H.topo H.valid H.unit hj
    rw [scale, Rat.pow_zero] at hx ⊢
    refine ⟨H.topo,H.valid,by decide,H.budget hj,hx,?_⟩
    rw [iterate, spent, show ((0+1 : Nat) : Rat) = 1 by decide +kernel, Rat.one_mul]
    exact initial_residual (H.budget hj) H.topo H.valid hx
  | succ j ih =>
    have prior := ih (by omega)
    refine ⟨H.topo,H.valid,by have := (scale_bounds (j+1)).1; grind,H.budget hj,
      spectra_at H.topo H.valid H.unit hj,?_⟩
    have he : spent m g h (j+1) = spent m g h j + charge m g (2^(h+2)) := by
      rw [spent, spent, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide +kernel]; grind
    rw [iterate, scale_succ, he]
    exact prior.advance_residual

theorem accurate {i : Nat} (hi : i < rs.length) :
    Accurate hn (exactAt hn (scale h) rs i) (decode (iterate hn rs L g h i)) := by
  have t := H.stage (Nat.le_refl h)
  have b := t.budget
  have hp := ((t.common hi).definite b.pos b.err b.depth (t.spectra i hi).1).1
  rw [saved hn _ _ L H.topo hi] at hp
  refine ⟨hp,(t.center hi).mono ?_⟩
  have := H.prec.final
  unfold spent charge
  grind

end Schedule

/-- The final decoder receives just the computed coordinate observations. -/
def observed (hn : 3 ≤ m+1) (rs : List (Node (m+1))) (L g h i : Nat) : Option (Mat (m+1)) :=
  if i < rs.length then some (decode (iterate hn rs L g h i)) else none

theorem readout {b : Nat} (hn : 3 ≤ m+1) (hb : 0 < b) {x : Nat → Bool}
    {gs : List (Gate (m+1))} {s : Store (Val (m+1))} (ok : run x gs = some s)
    (cap : gs.countP Lift.Mixed.fee ≤ b^3)
    (hv : Legal (Lift.Mixed.net x gs).rows)
    (hx : Spectra hn 1 (Lift.Mixed.net x gs).rows 4)
    (hel : (Lift.Mixed.net x gs).rows.length+(m+1)+4096*b+8 ≤ 2^ell)
    (hp : 8*(4096*b+ell+4) ≤ p) (hL : p ≤ L+1) :
    Lift.Mixed.observe (model hn) x gs (observed hn (Lift.Mixed.net x gs).rows L (2^p) (4096*b)) =
      s.out := by
  have ht := (Lift.Mixed.wiring ok).1
  have H := Schedule.dyadic ht hv hx hel hp hL
  apply robust_readout hn hb ok cap
  intro _ i A _ hA _
  unfold exactRows at hA
  have hi : i < (Lift.Mixed.net x gs).rows.length := by
    by_cases hi : i < (Lift.Mixed.net x gs).rows.length
    · exact hi
    rw [read_outside _ (Nat.le_of_not_lt hi)] at hA; contradiction
  rw [read_exact hn _ ht hi] at hA
  cases Option.some.inj hA
  exact ⟨_,ite_eq_left hi,H.accurate hi⟩

#print axioms Schedule.dyadic
#print axioms Schedule.stage
#print axioms Schedule.accurate
#print axioms readout

end CCV.Slots.Mix
