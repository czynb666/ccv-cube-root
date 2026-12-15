import CCV.Slots.Permutation

namespace CCV.Slots

open CCV.Ball CCV.Spin CCV.Model CCV.Lift.Mixed

variable {n : Nat}

namespace Kraus

variable {hn : 2 ≤ n} {f : Mat n → Mat n → Mat n}

theorem scalarPart (h : Kraus (concrete hn) f) :
    Kraus (concrete hn) (fun A B => scalar (f A B).a) := by
  apply ((h.plus h.grade).scale (show (0 : Rat) ≤ 1/2 by decide +kernel)).congr
  intro A B; apply Mat.ext
  · simp only [scalar, scl, add, hat]; grind
  · intro i; simp only [scalar, scl, add, hat, Four.scale, Four.plus]; grind

theorem projector (h : Kraus (concrete hn) f) {S : Mat n} (hp : compress S (scalar 1) = S) :
    Kraus (concrete hn) (fun A B => scl (f A B).a S) := by
  apply (h.scalarPart.sandwich S).congr
  intro A B
  have ht := compress_scl (f A B).a S (scalar 1)
  rwa [scl_scalar, Rat.mul_one, hp] at ht

theorem rawScale (h : Kraus (concrete hn) f) (v : Form n) :
    Kraus (concrete hn) (fun A B => scl (f A B).a (Spin.Mixed.rawUnit v)) := by
  rcases Spin.Mixed.raw_cases hn v with ⟨t,ht,he⟩ | ⟨i,j,rfl⟩
  · apply (h.scalarPart.scale (Rat.le_of_lt ht)).congr
    intro A B; rw [he, scl_scalar, scl_scalar, Rat.mul_comm]
  · apply ((h.projector (compress_P_I hn i)).plus (h.projector (compress_P_I hn j))).congr
    intro A B; exact (Spin.Mixed.scl_add ..).symm

private theorem eq_of_test {A B : Mat n} (hd : 2 ≤ n)
    (h : ∀ u, q ((concrete hd).op A) u = q ((concrete hd).op B) u) : A = B := by
  apply (concrete hd).op_injective hd; funext u; apply (concrete hd).ext; intro t
  have e := h (addV t u)
  rw [(concrete hd).q_addV, (concrete hd).q_addV, h t, h u] at e
  grind

/-- Matrix identity for the fixed correction, even for singular raw B. -/
theorem correction {B : Mat n} (hb : (concrete hn).LE (scalar 0) B) :
    let K := inv (add B (scalar 1))
    let E := Spin.Mixed.corrector B
    add (compress K B) (compress E (scalar 1)) = E := by
  intro K E
  apply eq_of_test hn; intro u
  rw [(concrete hn).q_add, (concrete hn).q_compress, (concrete hn).q_compress,
    (concrete hn).q_scalar, Rat.one_mul]
  exact ((concrete hn).corrector_decomposition hb u).symm

theorem lcScale (h : Kraus (concrete hn) f) (v : Form n) :
    Kraus (concrete hn) (fun A B => scl (f A B).a ((ops (concrete hn)).lc v)) := by
  let M := Spin.Mixed.rawUnit v
  let K := inv (add M (scalar 1))
  let E := Spin.Mixed.corrector M
  have hh : add (compress K M) (compress E (scalar 1)) = E :=
    correction (Spin.Mixed.raw_nonneg (concrete hn) hn v)
  apply (((h.rawScale v).sandwich K).plus (h.scalarPart.sandwich E)).congr
  intro A B
  have h1 := compress_scl (f A B).a E (scalar 1)
  rw [scl_scalar, Rat.mul_one] at h1
  rw [h1, compress_scl, ← Spin.Mixed.scl_add, hh, Spin.Mixed.lc_eq _ hn]

end Kraus

namespace Mix

abbrev rep (_hn : 3 ≤ n) := concrete (by omega : 2 ≤ n)

def Valid : Linear n → Prop
  | .perm f => AtomPermutation f
  | _ => True

def un (hn : 3 ≤ n) (o : Linear n) (A _B : Mat n) : Mat n :=
  (alg (model hn) (scalar 1)).un (.lin o) A

def bin (hn : 3 ≤ n) (o : Binary n) : Mat n → Mat n → Mat n :=
  (alg (model hn) (scalar 1)).bin o

variable (hn : 3 ≤ n)

theorem linear_kraus (o : Linear n) (ho : Valid o) : Kraus (rep hn) (un hn o) := by
  have h2 : 2 ≤ n := by omega
  have h := Kraus.left (rep hn)
  cases o with
  | dual =>
    apply (h.grade.scale (Rat.le_of_lt (Four.sigma_pos h2))).congr
    intro A B
    change _ = scl ((ops (rep hn)).sigma).a (hat A)
    rw [Spin.Mixed.sigma_eq _ h2]; rfl
  | perm p => exact Kraus.relabel h2 (f := p) ho
  | ellP i =>
    apply ((h.sandwich (P i)).scalarPart.scale (show (0 : Rat) ≤ 2 by decide)).congr
    intro A B
    change _ = scalar (ellP i A)
    rw [compress_P h2, scl_scalar]
    change scalar (2 * (ellP i A * (1/2))) = _
    congr 1; grind
  | scaledQ i =>
    have hp := Rat.inv_pos.mpr (Four.sigma_pos h2)
    apply ((h.sandwich (Q i)).scalarPart.scale
      (Rat.le_of_lt (Rat.mul_pos (show (0 : Rat) < 2 by decide) hp))).congr
    intro A B
    change _ = scl (inv ((ops (rep hn)).sigma)).a (scalar (ellQ i A))
    rw [Spin.Mixed.sigma_eq _ h2, inv_scalar, compress_Q h2, scl_scalar, scl_scalar]
    change scalar (2 * (Four.sigma n)⁻¹ * (ellQ i A * (1/2))) = scalar ((Four.sigma n)⁻¹ * ellQ i A)
    congr 1; grind

theorem binary_kraus (o : Binary n) : Kraus (rep hn) (bin hn o) := by
  have h2 : 2 ≤ n := by omega
  have l := Kraus.left (rep hn)
  have r := Kraus.right (rep hn)
  cases o with
  | add => exact l.plus r
  | seed t =>
    exact (l.projector (Spin.Mixed.proj_pos (rep hn) h2 t)).plus
      (r.projector (Spin.Mixed.proj_neg (rep hn) h2 t))
  | pack i j => exact (l.projector (compress_P_I h2 i)).plus (r.projector (compress_P_I h2 j))
  | addLc v => exact l.plus (r.lcScale v)

theorem linear_upper (o : Linear n) (ho : Valid o) :
    Upper 2 ((rep hn).op (un hn o (scalar 1) (scalar 1))) := by
  have h2 : 2 ≤ n := by omega
  have small (r : Rat) (hr : r ≤ 2) : Upper 2 ((rep hn).op (scalar r)) := by
    intro u; rw [(rep hn).q_scalar]; exact Rat.mul_le_mul_of_nonneg_right hr (N_nonneg u)
  cases o with
  | dual =>
    change Upper 2 ((rep hn).op (scl ((ops (rep hn)).sigma).a (hat (scalar 1))))
    rw [Spin.Mixed.sigma_eq _ h2, hat_scalar, scl_scalar, Rat.mul_one]
    exact small _ (Rat.le_trans (Four.sigma_le_one h2) (by decide))
  | perm f =>
    change Upper 2 ((rep hn).op (relabel f (scalar 1)))
    rw [Spin.Mixed.perm_scalar (f := f) ho]; exact small _ (by decide)
  | ellP i =>
    change Upper 2 ((rep hn).op (scalar (ellP i (scalar 1))))
    rw [ellP_scalar]; exact small _ (by decide)
  | scaledQ i =>
    change Upper 2 ((rep hn).op (scl (inv ((ops (rep hn)).sigma)).a (scalar (ellQ i (scalar 1)))))
    rw [Spin.Mixed.sigma_eq _ h2, inv_scalar, ellQ_scalar, scl_scalar, Rat.mul_one]
    apply small; change (Four.sigma n)⁻¹ ≤ 2
    simpa only [Rat.div_def, Rat.one_mul] using Four.inv_sigma_le_two h2

theorem binary_upper (o : Binary n) :
    Upper 2 ((rep hn).op (bin hn o (scalar 1) (scalar 1))) := by
  have h2 : 2 ≤ n := by omega
  intro u
  have hu := N_nonneg u
  cases o with
  | add =>
    change q ((rep hn).op (add (scalar 1) (scalar 1))) u ≤ _
    rw [(rep hn).q_add, (rep hn).q_scalar]; grind
  | seed t =>
    let S := (model hn).proj t
    change q ((rep hn).op (add (scl 1 S) (scl 1 (sub (scalar 1) S)))) u ≤ _
    rw [scl_one, scl_one, Spin.Mixed.add_compl, (rep hn).q_scalar]; grind
  | pack i j =>
    have hi (k : Fin n) : q ((rep hn).op (P k)) u ≤ N u := by
      have he := Spin.Mixed.projector_psd (rep hn) (Q_sq h2 k) u
      rw [← compl_P, (rep hn).q_sub, (rep hn).q_scalar] at he; grind
    change q ((rep hn).op (add (scl 1 (P i)) (scl 1 (P j)))) u ≤ _
    rw [scl_one, scl_one, (rep hn).q_add]; have := hi i; have := hi j; grind
  | addLc v =>
    have ht := (Spin.Mixed.corrector_range (rep hn) (Spin.Mixed.raw_nonneg (rep hn) h2 v)).2 u
    rw [(rep hn).q_scalar] at ht
    change q ((rep hn).op (add (scalar 1) (scl 1 ((ops (rep hn)).lc v)))) u ≤ _
    rw [scl_one, Spin.Mixed.lc_eq _ h2, (rep hn).q_add, (rep hn).q_scalar]; grind

#print axioms Kraus.correction
#print axioms linear_kraus
#print axioms binary_kraus
#print axioms linear_upper
#print axioms binary_upper

end Mix
end CCV.Slots
