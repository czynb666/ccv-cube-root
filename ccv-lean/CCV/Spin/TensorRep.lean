import CCV.Spin.TensorGamma

namespace CCV.Spin

open CCV.Ball

/-- Rational doubling: the second summand has weight `d n`. -/
structure Tensor (n : Nat) where
  fst : Half n
  snd : Half n

variable {n : Nat}

namespace Tensor

theorem ext {u v : Tensor n} (hf : u.fst = v.fst) (hs : u.snd = v.snd) : u = v := by
  cases u; cases v
  rw [Tensor.mk.injEq]
  exact ⟨hf, hs⟩

private theorem d_nonneg (n : Nat) : 0 ≤ d n := by
  by_cases hn : 2 ≤ n
  · exact Rat.le_of_lt (d_pos hn)
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> decide +kernel

instance (n : Nat) : Space (Tensor n) where
  addV u v := ⟨addV u.fst v.fst, addV u.snd v.snd⟩
  subV u v := ⟨subV u.fst v.fst, subV u.snd v.snd⟩
  smulV a u := ⟨smulV a u.fst, smulV a u.snd⟩
  ip u v := ip u.fst v.fst + d n * ip u.snd v.snd
  ip_symm u v := by rw [ip_symm u.fst, ip_symm u.snd]
  ip_add_left u v w := by simp only [ip_add_left]; grind
  ip_sub_left u v w := by simp only [ip_sub_left]; grind
  ip_smul_left a u v := by simp only [ip_smul_left]; grind
  ip_nonneg u := by
    have := ip_nonneg u.fst
    have := Rat.mul_nonneg (d_nonneg n) (ip_nonneg u.snd)
    grind

theorem ip_def (u v : Tensor n) : ip u v = ip u.fst v.fst + d n * ip u.snd v.snd := rfl

def zero (n : Nat) : Tensor n := ⟨Half.zero n, Half.zero n⟩

def basis (b : Bool) (p : Bits n) : Tensor n :=
  if b then ⟨Half.zero n, Half.basis p⟩ else ⟨Half.basis p, Half.zero n⟩

theorem ip_basis_fst (p : Bits n) (u : Tensor n) : ip (basis false p) u = u.fst p := by
  rw [ip_def]
  change ip (Half.basis p) u.fst + d n * ip (Half.zero n) u.snd = _
  rw [Half.ip_basis, Half.ip_zero, Rat.mul_zero, Rat.add_zero]

theorem ip_basis_snd (p : Bits n) (u : Tensor n) : ip (basis true p) u = d n * u.snd p := by
  rw [ip_def]
  change ip (Half.zero n) u.fst + d n * ip (Half.basis p) u.snd = _
  rw [Half.ip_basis, Half.ip_zero, Rat.zero_add]

theorem ext_ip (hn : 2 ≤ n) {u v : Tensor n} (h : ∀ t, ip t u = ip t v) : u = v := by
  apply ext
  · funext p
    simpa only [ip_basis_fst] using h (basis false p)
  · funext p
    have he := h (basis true p)
    rw [ip_basis_snd, ip_basis_snd] at he
    have := Rat.mul_inv_cancel _ (Rat.ne_of_gt (d_pos hn))
    grind

theorem eq_zero (hn : 2 ≤ n) {u : Tensor n} (h : N u = 0) : u = zero n := by
  change N u.fst + d n * N u.snd = 0 at h
  have hf := N_nonneg u.fst
  have hs := N_nonneg u.snd
  have := Rat.mul_nonneg (d_nonneg n) hs
  apply ext
  · exact Half.eq_zero (by grind)
  · apply Half.eq_zero
    by_cases hp : 0 < N u.snd
    · have := Rat.mul_pos (d_pos hn) hp
      grind
    · grind

theorem N_pos (hn : 2 ≤ n) {u : Tensor n} (hu : u ≠ zero n) : 0 < N u := by
  have := N_nonneg u
  have h : N u ≠ 0 := fun he => hu (eq_zero hn he)
  grind

theorem null (hn : 2 ≤ n) {u : Tensor n} (h : N u = 0) (t : Tensor n) : ip t u = 0 := by
  rw [eq_zero hn h]
  simp only [ip_def, zero, Half.ip_zero_right, Rat.mul_zero, Rat.add_zero]

/-- The off-diagonal blocks avoid adjoining a square root of `d n`. -/
def W (z : Z n) (u : Tensor n) : Tensor n :=
  ⟨smulV (d n) (Half.gamma z u.snd), Half.gamma z u.fst⟩

def f (n : Nat) : Tensor n := basis false (.first n)

theorem unit (n : Nat) : N (f n) = 1 := by
  rw [N, f, ip_basis_fst]
  exact Half.basis_self (.first n)

theorem off (z : Z n) : ip (f n) (W z (f n)) = 0 := by
  rw [f, ip_basis_fst]
  change d n * Half.gamma z (Half.zero n) (.first n) = 0
  rw [Half.gamma_zero]
  exact Rat.mul_zero _

theorem W_sa (z : Z n) : SA (W z) := by
  intro u v
  simp only [ip_def, W, ip_smul_left, ip_smul_right]
  rw [Half.gamma_sa z u.fst v.snd, Half.gamma_sa z u.snd v.fst]
  exact Rat.add_comm ..

theorem W_add (z y : Z n) (u : Tensor n) :
    W (Four.plus z y) u = addV (W z u) (W y u) := by
  rw [W, Half.gamma_add, Half.gamma_add]
  apply ext
  · funext p
    exact Rat.mul_add (d n) (Half.gamma z u.snd p) (Half.gamma y u.snd p)
  · rfl

theorem W_smul (r : Rat) (z : Z n) (u : Tensor n) :
    W (Four.scale r z) u = smulV r (W z u) := by
  rw [W, Half.gamma_scale, Half.gamma_scale]
  apply ext
  · funext p
    change d n * (r * Half.gamma z u.snd p) = r * (d n * Half.gamma z u.snd p)
    grind
  · rfl

theorem W_square (z : Z n) (u : Tensor n) : W z (W z u) = smulV (dot z z) u := by
  simp only [W, Half.gamma_smul, Half.gamma_square]
  apply ext
  · funext p
    exact (Rat.mul_assoc (d n) (Four.sum (fun i => z i * z i)) (u.fst p)).symm
  · funext p
    exact (Rat.mul_assoc (d n) (Four.sum (fun i => z i * z i)) (u.snd p)).symm

#print axioms ext_ip
#print axioms N_pos
#print axioms W_sa
#print axioms W_square

end Tensor

def concrete (hn : 2 ≤ n) : Rep n (Tensor n) where
  W := Tensor.W
  f := Tensor.f n
  ext := Tensor.ext_ip hn
  null := Tensor.null hn
  unit := Tensor.unit n
  off := Tensor.off
  sa := Tensor.W_sa
  add := Tensor.W_add
  smul := Tensor.W_smul
  square := Tensor.W_square

#print axioms concrete

end CCV.Spin
