import CCV.Spin.Support
import CCV.Lift.MixedCompare
import CCV.Four.Index

namespace CCV.Spin

open CCV.Ball CCV.Lift.Mixed CCV.Model

variable {n : Nat} {V : Type} [Space V] (R : Rep n V)

/-- A forward index table acts by pushing coefficients, with no inverse table. -/
def relabel (f : Fin n → Fin n) (A : Mat n) : Mat n := ⟨A.a, Four.push f A.z⟩

def ops : Ops n (Mat n) where
  num k := scalar (k : Rat)
  add := add
  sub := sub
  scale x := scl x.a
  inv := inv
  P := P
  hat := hat
  perm := relabel
  ellP i x := scalar (ellP i x)
  ellQ i x := scalar (ellQ i x)
  compress := compress
  pinv := pinv
  onSupport := R.Supported
  le := R.LE
  det x := scalar (det x)
  max x y := scalar (if x.a ≤ y.a then y.a else x.a)

namespace Mixed

variable {A B : Mat n} {r t : Rat}

theorem add_zero (A : Mat n) : add A (scalar 0) = A :=
  Mat.ext (Rat.add_zero _) (fun _ => Rat.add_zero _)

theorem scl_add (t : Rat) (A B : Mat n) : scl t (add A B) = add (scl t A) (scl t B) :=
  Mat.ext (Rat.mul_add ..) (fun _ => Rat.mul_add ..)

theorem add_compl (A : Mat n) : add A (sub (scalar 1) A) = scalar 1 := by
  apply Mat.ext
  · simp only [add, sub]; grind
  · intro i; simp only [add, sub, Four.plus]; grind

theorem unit_laws : UnitLaws (ops R) := ⟨inv_one, scl_one, add_compl⟩

theorem pos_scalar (ht : 0 < t) : (ops R).positive (scalar t) := by
  refine ⟨?_, R.pd_nonneg (R.scalar_pd ht), fun h => Rat.ne_of_gt ht (scalar_inj h)⟩
  change scl t (scalar 1) = _
  rw [scl_scalar, Rat.mul_one]

theorem positive_iff : (ops R).positive A ↔ ∃ t : Rat, 0 < t ∧ A = scalar t := by
  constructor
  · rintro ⟨h, le, ne⟩
    change scl A.a (scalar 1) = A at h
    rw [scl_scalar, Rat.mul_one] at h
    have h0 : 0 ≤ A.a := (R.le_iff.mp le).1
    have hne : A.a ≠ 0 := by
      intro e
      rw [e] at h
      exact ne h.symm
    exact ⟨A.a, by grind, h.symm⟩
  · rintro ⟨t, ht, rfl⟩; exact pos_scalar R ht

theorem pd_iff (hn : 2 ≤ n) : (ops R).PD A ↔ R.PD A := R.support_full hn

theorem inv_pos (h : (ops R).positive A) : (ops R).positive (inv A) := by
  obtain ⟨t, ht, rfl⟩ := (positive_iff R).mp h
  rw [inv_scalar]; exact pos_scalar R (Rat.inv_pos.mpr ht)

theorem add_pos (h : (ops R).positive A) (k : (ops R).positive B) :
    (ops R).positive (add A B) := by
  obtain ⟨t, ht, rfl⟩ := (positive_iff R).mp h
  obtain ⟨s, hs, rfl⟩ := (positive_iff R).mp k
  rw [add_scalar]; exact pos_scalar R (by grind)

theorem sigma_eq (hn : 2 ≤ n) : (ops R).sigma = scalar (Four.sigma n) := by
  have hs : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
    have h := Rat.natCast_add (n-1) 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), show ((1 : Nat) : Rat) = 1 by decide +kernel] at h
    grind
  change scl (n : Rat) (inv (scalar ((2 * (n-1) : Nat) : Rat))) = _
  rw [inv_scalar, scl_scalar, Rat.natCast_mul, hs, show ((2 : Nat) : Rat) = 2 by decide +kernel,
    Four.sigma, Rat.div_def]

theorem factor_pos (hn : 2 ≤ n) (u : Val n) : (ops R).positive ((ops R).factor u) := by
  cases u with
  | bit => exact pos_scalar R (t := 1) (by decide)
  | plane => rw [Ops.factor, sigma_eq R hn]; exact pos_scalar R (Four.sigma_pos hn)

theorem mult_pos (hn : 2 ≤ n) (hr : 0 < r) (u : Val n) :
    (ops R).positive ((ops R).multiplier (scalar r) u) := by
  obtain ⟨c, hc, he⟩ := (positive_iff R).mp (factor_pos R hn u)
  change (ops R).positive (scl (inv (scalar (n := n) r)).a ((ops R).factor u))
  rw [he, inv_scalar, scl_scalar]
  exact pos_scalar R (Rat.mul_pos (Rat.inv_pos.mpr hr) hc)

theorem mult_cancel (hn : 2 ≤ n) (r : Rat) (u : Val n) (S : Mat n) :
    (ops R).scale ((ops R).multiplier (scalar r) u)
      ((ops R).scale ((ops R).inv ((ops R).factor u)) S) =
    (ops R).scale ((ops R).inv (scalar r)) S := by
  obtain ⟨c, hc, he⟩ := (positive_iff R).mp (factor_pos R hn u)
  rw [Ops.multiplier, he]
  change scl (scl (inv (scalar (n := n) r)).a (scalar (n := n) c)).a
    (scl (inv (scalar (n := n) c)).a S) = scl (inv (scalar (n := n) r)).a S
  rw [inv_scalar, inv_scalar, scl_scalar, scl_scl]
  change scl (r⁻¹ * c * c⁻¹) S = scl r⁻¹ S
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hc), Rat.mul_one]

theorem proj_pos (hn : 2 ≤ n) (u : Val n) : (ops R).projector ((ops R).proj u) := by
  rcases u with (_ | _) | (_ | i | _)
  · exact compress_zero _
  · exact compress_one _
  · exact compress_zero _
  · exact compress_P_I hn i
  · exact compress_one _

theorem proj_neg (hn : 2 ≤ n) (u : Val n) :
    (ops R).projector ((ops R).compl ((ops R).proj u)) := by
  have hz : sub (n := n) (scalar 1) (scalar 0) = scalar 1 := by rw [sub_scalar]; congr 1; grind
  have ho : sub (n := n) (scalar 1) (scalar 1) = scalar 0 := by rw [sub_scalar, Rat.sub_self]
  rcases u with (_ | _) | (_ | i | _)
  · change compress (sub (scalar 1) (scalar (n := n) 0)) (scalar 1) = sub (scalar 1) (scalar 0)
    rw [hz, compress_one]
  · change compress (sub (scalar 1) (scalar (n := n) 1)) (scalar 1) = sub (scalar 1) (scalar 1)
    rw [ho, compress_zero]
  · exact show compress (sub (scalar 1) (scalar (n := n) 0)) (scalar 1) = sub (scalar 1) (scalar 0)
      by rw [hz, compress_one]
  · change compress (sub (scalar 1) (P i)) (scalar 1) = sub (scalar 1) (P i)
    rw [compl_P, compress_Q_I hn]
  · exact show compress (sub (scalar 1) (scalar (n := n) 1)) (scalar 1) = sub (scalar 1) (scalar 1)
      by rw [ho, compress_zero]

#print axioms unit_laws
#print axioms positive_iff
#print axioms sigma_eq
#print axioms proj_pos
#print axioms proj_neg

end Mixed
end CCV.Spin
