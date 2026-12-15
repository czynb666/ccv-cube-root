import CCV.Spin.Seed

namespace CCV.Spin.Mixed

open CCV.Ball CCV.Model CCV.Lift.Mixed

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {A B : Mat n} {r : Rat}
    {s : Plane n} {c : Ticket n (Mat n)}

theorem directions_iff (hn : 2 ≤ n) : (ops R).directions (scalar r) (.plane s) A c ↔
    R.LE (compress (Cone.proj s) (inv A)) (scl r⁻¹ c.C) ∧
    R.LE (compress (sub (scalar 1) (Cone.proj s)) A) (scl (r⁻¹ * Four.sigma n) c.D) := by
  rw [Ops.directions, Ops.bound, Ops.bound, plane_proj, Ops.multiplier, Ops.factor,
    sigma_eq R hn, show (ops R).inv (scalar r) = scalar r⁻¹ from inv_scalar _]
  rfl

variable {f : Fin n → Fin n}

private theorem reindex (hf : AtomPermutation f) {A B : Mat n}
    (ha : A.a = B.a) (hz : ∀ i, A.z i = B.z (f i)) : relabel f A = B := by
  refine Mat.ext ha ?_; intro j
  obtain ⟨i,rfl⟩ := hf.2 j
  exact (Four.push_apply hf.1 A.z i).trans (hz i)

theorem perm_dot (hf : AtomPermutation f) (z y : Z n) :
    dot (Four.push f z) (Four.push f y) = dot z y := by
  have e : (fun i => Four.push f z i * Four.push f y i) = Four.push f (fun j => z j * y j) := by
    funext i
    obtain ⟨j,rfl⟩ := hf.2 i
    simp only [Four.push_apply hf.1]
  rw [dot, dot, e]
  exact congrArg (d n * ·) (Four.mass_push f (fun j => z j * y j))

theorem perm_det (hf : AtomPermutation f) (A : Mat n) : det (relabel f A) = det A := by
  simp only [det, relabel, perm_dot hf]

theorem perm_scalar (hf : AtomPermutation f) (t : Rat) : relabel f (scalar t) = scalar t :=
  reindex hf rfl (fun _ => rfl)

theorem perm_sub (hf : AtomPermutation f) (A B : Mat n) :
    relabel f (sub A B) = sub (relabel f A) (relabel f B) := by
  refine reindex hf rfl ?_; intro i; simp only [sub, relabel, Four.push_apply hf.1]

theorem perm_scl (hf : AtomPermutation f) (t : Rat) (A : Mat n) :
    relabel f (scl t A) = scl t (relabel f A) := by
  refine reindex hf rfl ?_; intro i; simp only [scl, relabel, Four.scale, Four.push_apply hf.1]

theorem perm_hat (hf : AtomPermutation f) (A : Mat n) : relabel f (hat A) = hat (relabel f A) := by
  refine reindex hf rfl ?_; intro i; simp only [hat, relabel, Four.push_apply hf.1]

theorem perm_inv (hf : AtomPermutation f) (A : Mat n) : relabel f (inv A) = inv (relabel f A) := by
  rw [inv, perm_scl hf, perm_hat hf, inv, perm_det hf]

theorem perm_compress (hf : AtomPermutation f) (S A : Mat n) :
    relabel f (compress S A) = compress (relabel f S) (relabel f A) := by
  rw [compress_eq, perm_sub hf, perm_scl hf, perm_scl hf, perm_hat hf, compress_eq, perm_det hf]
  simp only [relabel, perm_dot hf]

theorem perm_proj (hf : AtomPermutation f) (s : Plane n) :
    relabel f (Cone.proj s) = Cone.proj (s.permute f) := by
  cases s with
  | bot | top => exact perm_scalar hf _
  | atom i =>
    refine reindex hf rfl ?_; intro j
    have e : f j = f i ↔ j = i := ⟨fun h => hf.1 h, congrArg f⟩
    simp only [Cone.proj, Plane.permute, P, Four.scale, normal, Four.spike, e]

theorem perm_le (hf : AtomPermutation f) (h : R.LE A B) : R.LE (relabel f A) (relabel f B) := by
  rw [R.le_iff, ← perm_sub hf, perm_det hf]
  exact R.le_iff.mp h

theorem perm_dirs (hn : 2 ≤ n) (hf : ((List.finRange n).map f).Nodup)
    (ha : (ops R).PD A) (h : (ops R).directions (scalar r) (.plane s) A c) :
    (ops R).PD ((ops R).perm f A) ∧ (ops R).directions (scalar r) (.plane (s.permute f))
      ((ops R).perm f A) ((ops R).relabel f s c) := by
  have p := (atomTable_nodup_iff f).mp hf
  constructor
  · apply (pd_iff R hn).mpr
    change R.PD (relabel f A)
    rw [R.pd_iff, perm_det p]
    exact R.pd_iff.mp ((pd_iff R hn).mp ha)
  · rw [directions_iff R hn] at h ⊢
    have lo := perm_le R p h.1
    have hi := perm_le R p h.2
    rw [perm_compress p, perm_proj p, perm_inv p, perm_scl p] at lo
    rw [perm_compress p, perm_sub p, perm_scalar p, perm_proj p, perm_scl p] at hi
    exact ⟨lo, hi⟩

theorem hat_scl (t : Rat) (A : Mat n) : hat (scl t A) = scl t (hat A) := by
  refine Mat.ext rfl ?_; intro i; simp only [hat, scl, Four.scale]; grind

theorem hat_sub (A B : Mat n) : hat (sub A B) = sub (hat A) (hat B) := by
  refine Mat.ext rfl ?_; intro i; simp only [hat, sub]; grind

theorem hat_hat (A : Mat n) : hat (hat A) = A := by
  refine Mat.ext rfl ?_; intro i; simp only [hat]; grind

theorem inv_hat (A : Mat n) : inv (hat A) = hat (inv A) := by
  rw [inv, inv, det_hat, hat_scl]

theorem hat_compress (S A : Mat n) : hat (compress S A) = compress (hat S) (hat A) := by
  rw [compress_eq, hat_sub, hat_scl, hat_scl, compress_eq, det_hat]
  simp only [hat, dot_neg_left, dot_neg_right]; congr 3 <;> grind

theorem hat_le (h : R.LE A B) : R.LE (hat A) (hat B) := by
  rw [R.le_iff, ← hat_sub, det_hat]; exact R.le_iff.mp h

theorem inv_scl {t : Rat} (ht : 0 < t) (A : Mat n) : inv (scl t A) = scl t⁻¹ (inv A) := by
  rw [inv, det_scl, hat_scl, scl_scl, inv, scl_scl, Rat.inv_mul_rev, Rat.inv_mul_rev]
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt ht)
  congr 1; grind

theorem dual_dirs (hn : 2 ≤ n) (ha : (ops R).PD A)
    (h : (ops R).directions (scalar r) (.plane s) A c) :
    let y := (ops R).scale (ops R).sigma ((ops R).hat ((ops R).inv A))
    (ops R).PD y ∧ (ops R).directions (scalar r) (.plane s.dual) y ((ops R).dual s c) := by
  have hp := Four.sigma_pos hn
  have hA := (pd_iff R hn).mp ha
  rw [directions_iff R hn] at h
  rw [sigma_eq R hn]
  refine ⟨(pd_iff R hn).mpr (R.scl_pd hp (R.hat_pd (R.inv_pd hA))), ?_⟩
  apply (directions_iff R hn).mpr
  have lo := R.scl_mono (Rat.le_of_lt (Rat.inv_pos.mpr hp)) (hat_le R h.2)
  have hi := R.scl_mono (Rat.le_of_lt hp) (hat_le R h.1)
  rw [← Cone.proj_dual, hat_compress, hat_hat, hat_scl, scl_scl,
    show (Four.sigma n)⁻¹ * (r⁻¹ * Four.sigma n) = r⁻¹ from by
      have := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp); grind] at lo
  rw [hat_compress, hat_scl, scl_scl, Rat.mul_comm (Four.sigma n) r⁻¹] at hi
  have he : inv (hat (inv A)) = hat A := by
    rw [inv_hat, inv_inv (Rat.ne_of_gt (R.det_pos hA))]
  constructor
  · change R.LE (compress _ (inv (scl (Four.sigma n) (hat (inv A))))) _
    rw [inv_scl hp, he, compress_scl]; exact lo
  · change R.LE (compress _ (scl (Four.sigma n) (hat (inv A)))) _
    rw [← Cone.proj_dual, Plane.dual_dual, compress_scl]; exact hi

#print axioms perm_compress
#print axioms perm_dirs
#print axioms dual_dirs

end CCV.Spin.Mixed
