import CCV.Spin.Base
import CCV.Ball.Probes

namespace CCV.Spin

open CCV.Ball

/-- Exactly the ordinary coefficients 0 through L and the extra endpoint slot. -/
structure Box (L : Nat) (V : Type) where
  cells : Fin (L+1) → V
  extra : V

namespace Box

variable {L n : Nat} {V : Type}

def read (k : Nat) (u : Box L V) : V :=
  if h : k ≤ L then u.cells ⟨k, Nat.lt_succ_of_le h⟩ else u.extra

theorem read_eq {k : Nat} (hk : k ≤ L) (u : Box L V) :
    read k u = u.cells ⟨k, Nat.lt_succ_of_le hk⟩ := by
  simp only [read, dite_eq_left hk]

theorem ext {u v : Box L V} (h : ∀ k, k ≤ L → read k u = read k v) (e : u.extra = v.extra) :
    u = v := by
  have c : u.cells = v.cells := by
    funext i
    have hi := Nat.le_of_lt_succ i.isLt
    simpa only [read_eq hi] using h i.val hi
  cases u; cases v
  simp only [Box.mk.injEq]
  exact ⟨c, e⟩

def diag (A : V → V) (u : Box L V) : Box L V := ⟨fun i => A (u.cells i), A u.extra⟩

theorem read_diag (A : V → V) (u : Box L V) (k : Nat) : read k (diag A u) = A (read k u) := by
  unfold read; split <;> rfl

theorem diag_inv {A B : V → V} (h : InvPair A B) :
    InvPair (diag (L := L) A) (diag B) := by
  constructor
  · intro u; apply ext _ (h.1 _); intro k _; rw [read_diag, read_diag, h.1]
  · intro u; apply ext _ (h.2 _); intro k _; rw [read_diag, read_diag, h.2]

def zip (f : V → V → V) (u v : Box L V) : Box L V :=
  ⟨fun i => f (u.cells i) (v.cells i), f u.extra v.extra⟩

theorem read_zip (f : V → V → V) (u v : Box L V) (k : Nat) :
    read k (zip f u v) = f (read k u) (read k v) := by
  unfold read; split <;> rfl

theorem extra_zip (f : V → V → V) (u v : Box L V) :
    (zip f u v).extra = f u.extra v.extra := rfl

theorem extra_diag (f : V → V) (u : Box L V) : (diag f u).extra = f u.extra := rfl

variable [Space V]

def pair (u v : Box L V) : Rat :=
  total (L+1) (fun k => ip (read k u) (read k v)) + ip u.extra v.extra

private theorem total_add (m : Nat) (f g : Nat → Rat) :
    total m (fun i => f i + g i) = total m f + total m g := by
  induction m with
  | zero => simp only [total, Rat.zero_add]
  | succ m ih => simp only [total, ih]; grind

private theorem total_sub (m : Nat) (f g : Nat → Rat) :
    total m (fun i => f i - g i) = total m f - total m g := by
  induction m with
  | zero => simp only [total, Rat.sub_self]
  | succ m ih => simp only [total, ih]; grind

private theorem total_scale (m : Nat) (a : Rat) (f : Nat → Rat) :
    total m (fun i => a * f i) = a * total m f := by
  induction m with
  | zero => simp only [total, Rat.mul_zero]
  | succ m ih => simp only [total, ih, Rat.mul_add]

private theorem total_nn (m : Nat) (f : Nat → Rat) (h : ∀ i, 0 ≤ f i) : 0 ≤ total m f := by
  induction m with
  | zero => exact Rat.le_refl
  | succ m ih => rw [total]; have := h m; grind

instance : Space (Box L V) where
  addV := zip addV
  subV := zip subV
  smulV r := diag (smulV r)
  ip := pair
  ip_symm u v := by
    simp only [pair, ip_symm (read _ u) (read _ v), ip_symm u.extra v.extra]
  ip_add_left u v z := by
    simp only [pair, read_zip, ip_add_left, total_add, extra_zip]
    grind
  ip_sub_left u v z := by
    simp only [pair, read_zip, ip_sub_left, total_sub, extra_zip]
    grind
  ip_smul_left a u z := by
    simp only [pair, read_diag, ip_smul_left, total_scale, extra_diag]
    grind
  ip_nonneg u := by
    have h := total_nn (L+1) (fun k => ip (read k u) (read k u)) (fun _ => ip_nonneg _)
    have := ip_nonneg u.extra
    unfold pair; grind

def layout (L : Nat) (V : Type) [Space V] : Layout L (Box L V) V := ⟨read, extra, fun _ _ => rfl⟩

theorem diagonal (A : V → V) : (layout L V).Diagonal (diag A) A :=
  ⟨fun k _ u => read_diag A u k, fun _ => rfl⟩

def shift (u : Box L V) : Box L V :=
  ⟨fun i => if i.val = 0 then smulV 0 u.extra else smulV (1/2) (read (i.val - 1) u),
    smulV (1/8) (addV (read L u) u.extra)⟩

theorem shift_spec : (layout L V).Shift shift := by
  refine ⟨?_, ?_, fun _ => rfl⟩
  · intro u
    change N (read 0 (shift u)) = 0
    rw [read_eq (Nat.zero_le _)]
    change ip (smulV 0 u.extra) (smulV 0 u.extra) = 0
    rw [ip_smul_left, Rat.zero_mul]
  · intro k hk u
    change read (k+1) (shift u) = smulV (1/2) (read k u)
    rw [read_eq hk]
    simp only [shift, Nat.succ_ne_zero, ite_false]
    rfl

def single (k : Nat) (z : V) : Box L V :=
  ⟨fun i => if i.val = k then z else smulV 0 z, smulV 0 z⟩

def star (z : V) : Box L V := ⟨fun _ => smulV 0 z, z⟩

theorem read_single {j : Nat} (hj : j ≤ L) (k : Nat) (z : V) :
    read j (single (L := L) k z) = if j = k then z else smulV 0 z := by
  rw [read_eq hj]; rfl

theorem read_star {j : Nat} (hj : j ≤ L) (z : V) : read j (star (L := L) z) = smulV 0 z := by
  rw [read_eq hj]; rfl

theorem total_point (m k : Nat) (f : Nat → Rat)
    (h : ∀ i, i < m → i ≠ k → f i = 0) : total m f = if k < m then f k else 0 := by
  induction m with
  | zero => simp only [total, Nat.not_lt_zero, ite_false]
  | succ m ih =>
    rw [total, ih (fun i hi => h i (by omega))]
    by_cases e : m = k
    · subst m; simp [Rat.zero_add]
    · rw [h m (by omega) e]; split <;> split <;> first | omega | grind

theorem pair_single {k : Nat} (hk : k ≤ L) (z : V) (u : Box L V) :
    ip (single k z) u = ip z (read k u) := by
  change pair (single k z) u = _
  unfold pair
  rw [total_point _ k _ (by
    intro i hi he
    rw [read_single (Nat.le_of_lt_succ hi), ite_eq_right he, ip_smul_left, Rat.zero_mul]),
    ite_eq_left (show k < L+1 from Nat.lt_succ_of_le hk), read_single hk, ite_eq_left rfl]
  change _ + ip (smulV 0 z) _ = _
  rw [ip_smul_left, Rat.zero_mul, Rat.add_zero]

theorem pair_star (z : V) (u : Box L V) : ip (star z) u = ip z u.extra := by
  change pair (star z) u = _
  unfold pair
  rw [total_point _ (L+1) _ (by
    intro i hi _; rw [read_star (Nat.le_of_lt_succ hi), ip_smul_left, Rat.zero_mul]),
    ite_eq_right (Nat.lt_irrefl _), Rat.zero_add]
  rfl

private theorem first_proj (f : Nat → Rat) (m : Nat) (h : ∀ i, 0 < i → i ≤ m → f i = 0) :
    ordinaryProj (m+1) f = f 0 := by
  induction m with
  | zero => simp only [ordinaryProj, Rat.pow_zero, Rat.one_mul, Rat.zero_add]
  | succ m ih =>
    rw [ordinaryProj, ih (fun i hi hj => h i hi (by omega)), h (m+1) (by omega) (by omega),
      Rat.mul_zero, Rat.add_zero]

def probes (R : Rep n V) (L : Nat) : Probes (layout L V) where
  slot := single
  star := star
  pair _ hk := pair_single hk
  last := pair_star
  same k hk z := by change read k _ = _; rw [read_single hk, ite_eq_left rfl]
  sameStar _ := rfl
  other k hk hkL z v := by
    change ip v (read k (single (L := L) 0 z)) = 0
    rw [read_single hkL, ite_eq_right (by omega), ip_smul_right, Rat.zero_mul]
  otherStar z v := by change ip v (smulV 0 z) = 0; rw [ip_smul_right, Rat.zero_mul]
  zeroProj z := by
    apply R.ext; intro t
    rw [Layout.project_test, first_proj _ L (by
      intro i hi hiL
      change ip t (read i (single (L := L) 0 z)) = 0
      rw [read_single hiL, ite_eq_right (by omega), ip_smul_right, Rat.zero_mul])]
    change ip t (read 0 (single (L := L) 0 z)) + _ * ip t (smulV 0 z) = _
    rw [read_single (Nat.zero_le _), ite_eq_left rfl, ip_smul_right, Rat.zero_mul,
      Rat.mul_zero, Rat.add_zero]

#print axioms diag_inv
#print axioms shift_spec
#print axioms probes

end Box
end CCV.Spin
