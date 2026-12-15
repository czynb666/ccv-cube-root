import CCV.Spin.PlaneCoord
import CCV.Four.ChargeWeights

namespace CCV.Spin

open CCV.Four

variable {n : Nat}

/-- Actual linear combination, in the order used by the cone certificate. -/
def weighted (E : Fin n → Mat n) (w : Z n) : Mat n :=
  (List.finRange n).foldl (fun s i => add s (scl (w i) (E i))) (scalar 0)

def C (w : Z n) : Mat n := scl (sigma n)⁻¹ (weighted Q w)
def D (w : Z n) : Mat n := scl (sigma n)⁻¹ (weighted P w)

private theorem component (E : Fin n → Mat n) (w : Z n) (f : Mat n → Rat)
    (hz : f (scalar 0) = 0) (ha : ∀ A B, f (add A B) = f A + f B)
    (hs : ∀ t A, f (scl t A) = t * f A) :
    f (weighted E w) = sum (fun i => w i * f (E i)) := by
  suffices ∀ (is : List (Fin n)) (A : Mat n),
      f (is.foldl (fun s i => add s (scl (w i) (E i))) A) =
        f A + sumOn (fun i => w i * f (E i)) is by
    rw [weighted, this, hz, Rat.zero_add, sum]
  intro is
  induction is with
  | nil => intro A; rw [List.foldl_nil, sumOn, Rat.add_zero]
  | cons i is ih => intro A; rw [List.foldl_cons, ih, ha, hs, sumOn, Rat.add_assoc]

theorem weighted_a (E : Fin n → Mat n) (w : Z n) :
    (weighted E w).a = sum (fun i => w i * (E i).a) :=
  component E w Mat.a rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem weighted_z (E : Fin n → Mat n) (w : Z n) (j : Fin n) :
    (weighted E w).z j = sum (fun i => w i * (E i).z j) :=
  component E w (fun A => A.z j) rfl (fun _ _ => rfl) (fun _ _ => rfl)

private theorem sum_times (w f : Z n) (t : Rat) :
    sum (fun i => t * w i * f i) = t * sum (fun i => w i * f i) := by
  simp only [Rat.mul_assoc, sum_mul]

private theorem sum_spike_times (i : Fin n) (x : Rat) (f : Z n) :
    sum (fun j => spike i x j * f j) = x * f i := by
  have e : (fun j => spike i x j * f j) = spike i (x * f i) := by
    funext j; by_cases h : j = i <;> simp [spike, h]
  rw [e, sum_spike]

theorem weighted_plus (E : Fin n → Mat n) (w v : Z n) :
    weighted E (plus w v) = add (weighted E w) (weighted E v) := by
  apply Mat.ext
  · simp only [add, weighted_a, plus, Rat.add_mul, sum_add]
  · intro j; simp only [add, plus, weighted_z, Rat.add_mul, sum_add]

theorem weighted_scale (E : Fin n → Mat n) (t : Rat) (w : Z n) :
    weighted E (scale t w) = scl t (weighted E w) := by
  apply Mat.ext
  · simp only [scl, weighted_a, scale]; exact sum_times w (fun i => (E i).a) t
  · intro j; simp only [scl, weighted_z, scale]; exact sum_times w (fun i => (E i).z j) t

theorem weighted_spike (E : Fin n → Mat n) (i : Fin n) (x : Rat) :
    weighted E (spike i x) = scl x (E i) := by
  apply Mat.ext
  · rw [weighted_a]; exact sum_spike_times i x (fun j => (E j).a)
  · intro k; rw [weighted_z]; exact sum_spike_times i x (fun j => (E j).z k)

private theorem weighted_normal_component (w : Z n) (j : Fin n) :
    sum (fun i => w i * normal i j) = w j - mass w / (n : Rat) := by
  have e : (fun i => w i * normal i j) =
      fun i => spike j (w j) i - (n : Rat)⁻¹ * w i := by
    funext i
    by_cases h : i = j
    · subst i; simp only [normal, spike, Rat.div_def]; grind
    · simp only [normal, spike, ite_eq_right h, ite_eq_right (Ne.symm h), Rat.div_def]; grind
  rw [e, sum_sub, sum_spike, sum_mul, mass, Rat.div_def, Rat.mul_comm (sum w)]

theorem weighted_P (w : Z n) : weighted P w =
    ⟨mass w / 2, fun i => (w i - mass w / (n : Rat)) / 2⟩ := by
  apply Mat.ext
  · rw [weighted_a]
    change sum (fun i => w i * (1/2)) = mass w / 2
    rw [mass, Rat.div_def, Rat.div_def, Rat.mul_comm (sum w), ← sum_mul]
    apply congrArg sum; funext i; grind
  · intro j
    rw [weighted_z]
    change sum (fun i => w i * ((1/2) * normal i j)) = (w j - mass w / (n : Rat)) / 2
    rw [← weighted_normal_component, Rat.div_def, Rat.div_def, Rat.mul_comm (sum _), ← sum_mul]
    apply congrArg sum; funext i; grind

theorem weighted_Q (w : Z n) : weighted Q w = hat (weighted P w) := by
  apply Mat.ext
  · rw [weighted_a]; exact (weighted_a P w).symm
  · intro j
    simp only [hat, weighted_z, Q]
    rw [show -sum (fun i => w i * (P i).z j) =
      (-1) * sum (fun i => w i * (P i).z j) by grind, ← sum_mul]
    apply congrArg sum; funext i; grind

theorem hat_C (w : Z n) : hat (C w) = D w := by
  rw [C, weighted_Q, D]
  refine Mat.ext rfl ?_; intro i; simp only [hat, scl, scale]; grind

theorem hat_D (w : Z n) : hat (D w) = C w := by
  rw [D, C, weighted_Q]
  refine Mat.ext rfl ?_; intro i; simp only [hat, scl, scale]; grind

theorem C_a (w : Z n) : (C w).a = mass w / d n := by
  simp only [C, scl, weighted_Q, weighted_P, hat, d, Rat.div_def, Rat.inv_mul_rev]
  grind

theorem C_z (w : Z n) (i : Fin n) :
    (C w).z i = (mass w / (n : Rat) - w i) / d n := by
  simp only [C, scl, scale, weighted_Q, weighted_P, hat, d, Rat.div_def, Rat.inv_mul_rev]
  grind

theorem D_a (w : Z n) : (D w).a = mass w / d n := by
  rw [← hat_C]; exact C_a w

theorem D_z (w : Z n) (i : Fin n) :
    (D w).z i = (w i - mass w / (n : Rat)) / d n := by
  simp only [← hat_C, hat, C_z, Rat.div_def]; grind

theorem centered_C (hn : 2 ≤ n) (w : Z n) : Centered (C w) := by
  have e : (C w).z = fun i => (d n)⁻¹ * (mass w / (n : Rat) - w i) := by
    funext i; rw [C_z, Rat.div_def (b := d n), Rat.mul_comm]
  rw [Centered, e, sum_mul, sum_sub, sum_const, Rat.mul_comm (n : Rat),
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega : 0 < n))), mass]
  grind

theorem centered_D (hn : 2 ≤ n) (w : Z n) : Centered (D w) := by
  rw [← hat_C]; exact (centered_C hn w).hat

private theorem lin_add (t : Rat) (A B : Mat n) :
    scl t (add A B) = add (scl t A) (scl t B) := by
  apply Mat.ext (Rat.mul_add ..); intro i; exact Rat.mul_add ..

private theorem lin_scl (t s : Rat) (A : Mat n) : scl t (scl s A) = scl s (scl t A) := by
  apply Mat.ext
  · simp only [scl]; grind
  · intro i; simp only [scl, scale]; grind

theorem C_plus (w v : Z n) : C (plus w v) = add (C w) (C v) := by
  rw [C, weighted_plus, lin_add]; rfl

theorem D_plus (w v : Z n) : D (plus w v) = add (D w) (D v) := by
  rw [D, weighted_plus, lin_add]; rfl

theorem C_scale (t : Rat) (w : Z n) : C (scale t w) = scl t (C w) := by
  rw [C, weighted_scale, lin_scl]; rfl

theorem D_scale (t : Rat) (w : Z n) : D (scale t w) = scl t (D w) := by
  rw [D, weighted_scale, lin_scl]; rfl

theorem C_spike (i : Fin n) (x : Rat) : C (spike i x) = scl (x / sigma n) (Q i) := by
  rw [C, weighted_spike, Rat.div_def]
  apply Mat.ext
  · simp only [scl]; grind
  · intro j; simp only [scl, scale]; grind

theorem D_spike (i : Fin n) (x : Rat) : D (spike i x) = scl (x / sigma n) (P i) := by
  rw [D, weighted_spike, Rat.div_def]
  apply Mat.ext
  · simp only [scl]; grind
  · intro j; simp only [scl, scale]; grind

theorem C_uniform (hn : 2 ≤ n) (t : Rat) : C (uniform n t) = scalar t := by
  apply Mat.ext
  · rw [C_a, mass_uniform, ← d, Rat.mul_comm (d n), Rat.div_def, Rat.mul_assoc,
      Rat.mul_inv_cancel _ (Rat.ne_of_gt (d_pos hn)), Rat.mul_one]; rfl
  · intro i
    have e : mass (uniform n t) = t / ((n : Rat) - 1) * (n : Rat) := by
      rw [mass_uniform, ← uniform_mass_sigma, Rat.mul_comm]
    rw [C_z, e, Rat.div_def (b := (n : Rat)), Rat.mul_assoc,
      Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega : 0 < n))), uniform]
    simp only [scalar, Rat.div_def]; grind

theorem D_uniform (hn : 2 ≤ n) (t : Rat) : D (uniform n t) = scalar t := by
  rw [← hat_C, C_uniform hn]
  refine Mat.ext rfl ?_; intro i; exact (by decide : -(0 : Rat) = 0)

theorem C_charge (hn : 2 ≤ n) (w : Z n) (t : Rat) : C (charge w t) = add (C w) (scalar t) := by
  rw [charge, C_plus, C_uniform hn]

theorem D_charge (hn : 2 ≤ n) (w : Z n) (t : Rat) : D (charge w t) = add (D w) (scalar t) := by
  rw [charge, D_plus, D_uniform hn]

#print axioms weighted_P
#print axioms weighted_Q
#print axioms C_z
#print axioms D_z
#print axioms centered_C
#print axioms centered_D
#print axioms C_charge
#print axioms D_charge

end CCV.Spin
