import CCV.Lift.ScalarAlgebra

namespace CCV.Lift.Scalar

open Positive
variable {F : Type} [Positive F]

/-- Bound the small side after normalizing by the scale. -/
def Cert (R : F) (b : Bool) (X d : F) : Prop :=
  match b with
  | true => R * inv X ≤ d
  | false => R * X ≤ d

private theorem swap {R X d : F} (h : R * inv X ≤ d) : R * inv d ≤ X := by
  have k := mul_mono R (inv_anti h)
  rw [inv_mul, inv_inv, mul_inv_cancel] at k
  exact k

theorem cert_true_iff (R X d : F) : Cert R true X d ↔ R * inv d ≤ X := ⟨swap, swap⟩

theorem cert_false_iff (R X d : F) : Cert R false X d ↔ X ≤ d * inv R := by
  change R * X ≤ d ↔ _
  rw [mul_comm d]
  constructor
  · intro h
    have k := mul_mono (inv R) h
    rw [inv_mul_cancel] at k
    exact k
  · intro h
    have k := mul_mono R h
    rw [mul_inv_cancel] at k
    exact k

theorem source_cert (R : F) (b : Bool) : Cert R b (source R b) one := by
  cases b <;> change R * inv R ≤ one <;> rw [mul_inv] <;> exact le_refl _

theorem Cert.neg {b : Bool} {R X d : F} (h : Cert R b X d) : Cert R (!b) (inv X) d := by
  cases b with
  | false => change R * inv (inv X) ≤ d; rw [inv_inv]; exact h
  | true => exact h

variable {R X Y x y : F}

theorem meet_loss (R X Y : F) : R * meet R X Y = parallel (R * X) (R * Y) + half := by
  rw [meet, scale_bump, parallel_scale]

theorem join_loss (R X Y : F) :
    R * inv (join R X Y) = parallel (R * inv X) (R * inv Y) + half := by
  rw [join, inv_inv, scale_bump, ← parallel_scale, parallel, inv_inv, inv_inv]

theorem inv_meet_loss (R X Y : F) : R * inv (meet R X Y) ≤ R * inv X + R * inv Y := by
  have h : parallel X Y ≤ meet R X Y := le_add_left _ _
  have k := mul_mono R (inv_anti h)
  rw [parallel, inv_inv, mul_add] at k
  exact k

theorem plain_join_loss (R X Y : F) : R * join R X Y ≤ R * X + R * Y := by
  have h : inv (X + Y) ≤ bump R (inv (X + Y)) := le_add_left _ _
  have k := mul_mono R (inv_anti h)
  rw [inv_inv, mul_add] at k
  exact k

theorem cmp_tt (hx : Cert R true X x) (hy : Cert R true Y y) :
    Cert R true (meet R X Y) (x + y) ∧ Cert R true (join R X Y) (parallel x y + half) := by
  refine ⟨le_trans (inv_meet_loss R X Y) (add_mono hx hy), ?_⟩
  change R * inv (join R X Y) ≤ _
  rw [join_loss]
  exact add_mono (parallel_mono hx hy) (le_refl _)

theorem cmp_ff (hx : Cert R false X x) (hy : Cert R false Y y) :
    Cert R false (meet R X Y) (parallel x y + half) ∧ Cert R false (join R X Y) (x + y) := by
  refine ⟨?_, le_trans (plain_join_loss R X Y) (add_mono hx hy)⟩
  change R * meet R X Y ≤ _
  rw [meet_loss]
  exact add_mono (parallel_mono hx hy) (le_refl _)

theorem cmp_tf (hx : Cert R true X x) (hy : Cert R false Y y) :
    Cert R false (meet R X Y) (y + half) ∧ Cert R true (join R X Y) (x + half) := by
  change R * meet R X Y ≤ _ ∧ R * inv (join R X Y) ≤ _
  rw [meet_loss, join_loss]
  exact ⟨add_mono (le_trans (parallel_le_right _ _) hy) (le_refl _),
    add_mono (le_trans (parallel_le_left _ _) hx) (le_refl _)⟩

theorem cmp_ft (hx : Cert R false X x) (hy : Cert R true Y y) :
    Cert R false (meet R X Y) (x + half) ∧ Cert R true (join R X Y) (y + half) := by
  change R * meet R X Y ≤ _ ∧ R * inv (join R X Y) ≤ _
  rw [meet_loss, join_loss]
  exact ⟨add_mono (le_trans (parallel_le_left _ _) hx) (le_refl _),
    add_mono (le_trans (parallel_le_right _ _) hy) (le_refl _)⟩

#print axioms cert_true_iff
#print axioms cert_false_iff
#print axioms source_cert
#print axioms Cert.neg
#print axioms cmp_tt
#print axioms cmp_ff
#print axioms cmp_tf
#print axioms cmp_ft

end CCV.Lift.Scalar
