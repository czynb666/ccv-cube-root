import CCV.IndexExpr.Syntax

namespace CCV.IndexExpr.Expr.Bounds

/-- A constant when `d = 0`, otherwise `c * ((n+2)^d - 1)`. Keeping the
    coefficient separate avoids charging a whole power for each addition. -/
structure Cap where
  c : Nat
  d : Nat

namespace Cap

private def bits (c : Nat) := if c = 0 then 0 else c.log2 + 1

private theorem bits_lt (n c : Nat) : c < (n+2)^bits c := by
  unfold bits
  split
  · subst c; simp
  · exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_left (by omega) _)

private def weight (n d : Nat) := if d = 0 then 1 else (n+2)^d - 1

def val (a : Cap) (n : Nat) := a.c * weight n a.d

def degree (a : Cap) :=
  if a.c = 0 then 0 else if a.d = 0 then bits a.c else bits (a.c-1) + a.d

theorem val_lt (a : Cap) (n : Nat) : a.val n < (n+2)^a.degree := by
  unfold val degree weight
  by_cases hc : a.c = 0
  · simp [hc]
  by_cases hd : a.d = 0
  · simpa [hc, hd] using bits_lt n a.c
  rw [ite_eq_right hc, ite_eq_right hd, ite_eq_right hd, Nat.pow_add]
  have h : a.c ≤ (n+2)^bits (a.c-1) := by have := bits_lt n (a.c-1); omega
  have hp : 0 < (n+2)^a.d := Nat.pow_pos (by omega)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    (Nat.mul_le_mul_right _ h)

def input (k : Nat) : Cap := ⟨if k = 0 then 0 else 1, k⟩

theorem input_val (k n : Nat) : (input k).val n = (n+2)^k - 1 := by
  by_cases hk : k = 0 <;> simp [val, weight, input, hk]

@[simp] theorem const_val (c n : Nat) : val ⟨c, 0⟩ n = c := by simp [val, weight]

private theorem grow (n d r t : Nat) (h : d + r ≤ t) :
    ((n+2)^d - 1) * 2^r ≤ (n+2)^t - 1 := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) r))
  rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add]
  exact Nat.le_trans (Nat.sub_le_sub_left (Nat.pow_pos (by omega)) _)
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) h) 1)

/-- Raising a monomial's degree by `r` saves a factor `2^r`. A constant
    first needs degree one to fit the strict-power convention. -/
private theorem shift (n d r t : Nat) (h : d ≤ t) (hr : r ≤ t - max 1 d) :
    weight n d * 2^r ≤ weight n t := by
  by_cases ht : t = 0
  · have hd : d = 0 := by omega
    have he : r = 0 := by omega
    simp [hd, he, ht]
  unfold weight
  rw [ite_eq_right ht]
  apply Nat.le_trans _ (grow n (max 1 d) r t (by omega))
  apply Nat.mul_le_mul_right
  by_cases hd : d = 0
  · simp [hd]
  · rw [ite_eq_right hd, Nat.max_eq_right (by omega : 1 ≤ d)]
    exact Nat.le_refl _

private def coeff (a : Cap) (t : Nat) : Nat :=
  let r := min (t - max 1 a.d) (bits a.c)
  if a.c = 0 then 0 else (a.c - 1) / 2^r + 1

private theorem promote (a : Cap) (n t : Nat) (h : a.d ≤ t) :
    a.val n ≤ a.coeff t * weight n t := by
  by_cases hc : a.c = 0
  · simp [val, hc]
  let r := min (t - max 1 a.d) (bits a.c)
  have hmul : a.c ≤ a.coeff t * 2^r := by
    have hx : a.c - 1 < ((a.c - 1) / 2^r + 1) * 2^r :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mp (Nat.lt_succ_self _)
    simp only [coeff, ite_eq_right hc]
    change a.c ≤ ((a.c - 1) / 2^r + 1) * 2^r
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ hmul)
  rw [Nat.mul_assoc, Nat.mul_comm (2^r)]
  exact Nat.mul_le_mul_left _ (shift n a.d r t h (Nat.min_le_left _ _))

def add (a b : Cap) : Cap :=
  let t := max a.d b.d
  ⟨a.coeff t + b.coeff t, t⟩

def join (a b : Cap) : Cap :=
  let t := max a.d b.d
  ⟨max (a.coeff t) (b.coeff t), t⟩

theorem add_val (a b : Cap) (n : Nat) : a.val n + b.val n ≤ (a.add b).val n := by
  simp only [val, add, Nat.add_mul]
  exact Nat.add_le_add (a.promote n _ (Nat.le_max_left _ _))
    (b.promote n _ (Nat.le_max_right _ _))

theorem join_val (a b : Cap) (n : Nat) : max (a.val n) (b.val n) ≤ (a.join b).val n := by
  apply Nat.max_le.mpr
  exact ⟨Nat.le_trans (a.promote n _ (Nat.le_max_left a.d b.d))
      (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)),
    Nat.le_trans (b.promote n _ (Nat.le_max_right a.d b.d))
      (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))⟩

def mul (a b : Cap) : Cap :=
  if a.c * b.c = 0 then ⟨0, 0⟩ else ⟨a.c * b.c, a.d + b.d⟩

private theorem weight_mul (n d e : Nat) : weight n d * weight n e ≤ weight n (d+e) := by
  by_cases hd : d = 0
  · simp [weight, hd]
  by_cases he : e = 0
  · simp [weight, he]
  simp only [weight, ite_eq_right hd, ite_eq_right he, ite_eq_right (by omega : d+e ≠ 0),
    Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le ((n+2)^e) 1))
  rw [Nat.sub_mul, Nat.one_mul]
  exact Nat.sub_le_sub_left (Nat.pow_pos (by omega)) _

theorem mul_val (a b : Cap) (n : Nat) : a.val n * b.val n ≤ (a.mul b).val n := by
  unfold val mul
  rw [Nat.mul_mul_mul_comm]
  split
  · rename_i h; simp [h]
  · exact Nat.mul_le_mul_left _ (weight_mul n a.d b.d)

def index (a : Cap) : Cap := if a.d = 0 then ⟨a.c - 1, 0⟩ else a

theorem index_val {a : Cap} {n i : Nat} (hi : i < a.val n) : i ≤ a.index.val n := by
  unfold index
  split
  · rename_i hd
    simp [val, weight, hd] at hi ⊢
    omega
  · exact Nat.le_of_lt hi

private theorem log_mono {x y : Nat} (h : x ≤ y) : x.log2 ≤ y.log2 := by
  by_cases hx : x = 0
  · subst x; exact Nat.zero_le _
  exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le hx) h)

def log (a : Cap) : Cap := if a.d = 0 then ⟨a.c.log2, 0⟩ else ⟨a.degree, 1⟩

theorem log_val {a : Cap} {n x : Nat} (h : x ≤ a.val n) : x.log2 ≤ a.log.val n := by
  unfold log
  split
  · rename_i hd
    simp [val, weight, hd] at h ⊢
    exact log_mono h
  · by_cases hx : x = 0
    · subst x; exact Nat.zero_le _
    have hpow : (n+2)^a.degree ≤ 2^(a.degree * (n+1)) := by
      rw [Nat.mul_comm, Nat.pow_mul]
      exact Nat.pow_le_pow_left (show n+2 ≤ 2^(n+1) from Nat.lt_two_pow_self) _
    have hl := (Nat.log2_lt hx).mpr (Nat.lt_of_le_of_lt h
      (Nat.lt_of_lt_of_le (a.val_lt n) hpow))
    simpa [val, weight] using Nat.le_of_lt hl

def top (a : Cap) : Cap := if a.d = 0 then ⟨2^a.c.log2, 0⟩ else a.join ⟨1, 0⟩

theorem top_val {a : Cap} {n x : Nat} (h : x ≤ a.val n) : 2^x.log2 ≤ a.top.val n := by
  unfold top
  split
  · rename_i hd
    simp [val, weight, hd] at h ⊢
    exact Nat.pow_le_pow_right (by decide) (log_mono h)
  · apply Nat.le_trans _ (a.join_val ⟨1, 0⟩ n)
    by_cases hx : x = 0
    · subst x; rw [const_val]; exact Nat.le_max_right _ _
    · exact Nat.le_trans (Nat.log2_self_le hx) (Nat.le_trans h (Nat.le_max_left _ _))

def bin (op : Bin) (a b : Cap) : Cap :=
  match op with
  | .add => a.add b
  | .mul => a.mul b
  | .sub | .div | .mod => a

theorem bin_val (op : Bin) {a b : Cap} {n x y : Nat} (hx : x ≤ a.val n) (hy : y ≤ b.val n) :
    op.eval x y ≤ (bin op a b).val n := by
  cases op with
  | add => exact Nat.le_trans (Nat.add_le_add hx hy) (add_val a b n)
  | mul => exact Nat.le_trans (Nat.mul_le_mul hx hy) (mul_val a b n)
  | sub => exact Nat.le_trans (Nat.sub_le x y) hx
  | div => exact Nat.le_trans (Nat.div_le_self x y) hx
  | mod => exact Nat.le_trans (Nat.mod_le x y) hx

#print axioms val_lt
#print axioms bin_val
#print axioms log_val
#print axioms top_val

end Cap
end CCV.IndexExpr.Expr.Bounds
