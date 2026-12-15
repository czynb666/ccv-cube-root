import CCV.Spin.Peak

namespace CCV.Spin.Mixed

open CCV.Ball CCV.Lift.Mixed CCV.Model

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {r : Rat} {A : Mat n}

private theorem full_bound (hn : 2 ≤ n) {w : Z n} (hw : Four.Full w)
    (h : (2 : Rat)^18 * Four.a w < r) : 65536 * (2 * (Four.mass w / d n)) ≤ r := by
  have hd : 1 ≤ d n := by have := half_lt_sigma hn; unfold d; grind
  have hl : Four.mass w / d n ≤ Four.mass w := by
    apply Rat.le_of_mul_le_mul_right _ (d_pos hn)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (d_pos hn))]
    have := Rat.mul_le_mul_of_nonneg_left hd (Rat.le_of_lt hw.mass_pos); grind
  have := hw.mass_le
  have := hw.b_le_a
  rw [show (2 : Rat)^18 = 262144 by decide +kernel] at h
  grind

private theorem dir_bound (hn : 2 ≤ n) (hr : 0 < r) {u : Four.Dir n} (hu : u.Valid)
    (h : ∀ t ∈ u.losses, (2 : Rat)^18 * t < r) : 65536 * (2 * (Cone.value u).a) ≤ r := by
  cases u with
  | empty => change (65536 : Rat) * (2 * 0) ≤ r; grind
  | atom i x =>
    have he := h x (.head _)
    rw [show (2 : Rat)^18 = 262144 by decide +kernel] at he
    change 0 < x at hu
    change 65536 * (2 * (x * (1/2))) ≤ r; grind
  | full w =>
    change 65536 * (2 * (C w).a) ≤ r
    rw [C_a]; exact full_bound hn (w := w) hu (h _ (.head _))

theorem cert_bound (hn : 2 ≤ n) (hr : 0 < r) {c : Ticket n (Mat n)} (hc : Formed (ops R) c)
    (peak : ∀ z ∈ (ops R).slots c, (2 : Rat)^18 * z.a < r) :
    65536 * (2 * c.C.a) ≤ r ∧ 65536 * (2 * c.D.a) ≤ r := by
  obtain ⟨u,hu,rfl⟩ := recover R hn hc
  rw [slots R hn hu] at peak
  have h (t : Rat) (ht : t ∈ u.losses) : (2 : Rat)^18 * t < r :=
    peak (scalar t) (List.mem_map.mpr ⟨t,ht,rfl⟩)
  cases u with
  | bit b x =>
    have he := h x (.head _)
    rw [show (2 : Rat)^18 = 262144 by decide +kernel] at he
    change 0 < x at hu
    cases b <;> simp only [ticket, bit, Bool.false_eq_true, ite_false, ite_true, scalar] <;> grind
  | plane w =>
    change w.Valid at hu
    change 65536 * (2 * (Cone.value w.pos).a) ≤ r ∧ 65536 * (2 * (Cone.dualValue w.neg).a) ≤ r
    rw [← Cone.hat_value]
    exact ⟨dir_bound hn hr hu.pos (fun t ht => h t (List.mem_append_left _ ht)),
      dir_bound hn hr hu.neg (fun t ht => h t (List.mem_append_right _ ht))⟩

theorem scaled_cert (hr : 0 < r) (ha : PSD (R.op A)) (h : 65536 * (2 * A.a) ≤ r) :
    Upper (1/65536) (R.op (scl r⁻¹ A)) := by
  have hh : PSD (R.op (hat A)) := R.psd_iff.mpr ⟨(R.psd_iff.mp ha).1,
    by rw [det_hat]; exact R.det_nonneg ha⟩
  intro u
  have e := hh u
  rw [q, R.op_hat, ip_sub_right, ip_smul_right, ← N] at e
  rw [R.q_scl, q, Rep.op, ip_add_right, ip_smul_right, ← N]
  apply Rat.le_of_mul_le_mul_left _ hr
  rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hr), Rat.one_mul]
  have := Rat.mul_le_mul_of_nonneg_right h (N_nonneg u); grind

theorem margin (hn : 2 ≤ n) (hr : 0 < r) {u : Val n} {c : Ticket n (Mat n)}
    (hc : Cert (ops R) (scalar r) u A c)
    (peak : ∀ z ∈ (ops R).slots c, (2 : Rat)^18 * z.a < r) :
    let S := (ops R).proj u
    Upper (1/65536) (R.op (compress S (inv A))) ∧
    Upper (1/65536) (R.op (compress (sub (scalar 1) S) A)) := by
  obtain ⟨hc1,hc2⟩ := cert_bound R hn hr hc.form peak
  have hp : PSD (R.op c.C) := hc.form.pos.psd
  have hq : PSD (R.op c.D) := hc.form.neg.psd
  have lo := scaled_cert R hr hp hc1
  have hi := scaled_cert R hr hq hc2
  have h1 := hc.pos
  have h2 := hc.neg
  rw [Ops.bound, show (ops R).inv (scalar r) = scalar r⁻¹ from inv_scalar _] at h1
  rw [Ops.bound, Ops.multiplier, show (ops R).inv (scalar r) = scalar r⁻¹ from inv_scalar _] at h2
  refine ⟨fun v => Rat.le_trans (h1 v) (lo v), fun v => Rat.le_trans (h2 v) ?_⟩
  cases u with
  | bit =>
    change q (R.op (scl (r⁻¹ * 1) c.D)) v ≤ _
    rw [Rat.mul_one]; exact hi v
  | plane =>
    rw [Ops.factor, sigma_eq R hn]
    change q (R.op (scl (r⁻¹ * Four.sigma n) c.D)) v ≤ _
    apply Rat.le_trans _ (hi v)
    rw [R.q_scl, R.q_scl]
    apply Rat.mul_le_mul_of_nonneg_right _ (hq v)
    have := Rat.mul_le_mul_of_nonneg_left (Four.sigma_le_one hn) (Rat.le_of_lt (Rat.inv_pos.mpr hr))
    rwa [Rat.mul_one] at this

#print axioms cert_bound
#print axioms scaled_cert
#print axioms margin

end CCV.Spin.Mixed
