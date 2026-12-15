import CCV.Ball.Layout

namespace CCV.Slots.Recip

open CCV.Ball

private theorem sum_empty (f : Nat → Rat) : total 0 f = 0 := rfl

private theorem sum_last (m : Nat) (f : Nat → Rat) : total (m+1) f = total m f + f m := rfl

theorem sum_congr {m : Nat} {f g : Nat → Rat} (h : ∀ i, i < m → f i = g i) :
    total m f = total m g := by
  induction m with
  | zero => rfl
  | succ m ih => rw [total, total, ih (fun i hi => h i (by omega)), h m (by omega)]

private theorem sum_head (m : Nat) (f : Nat → Rat) :
    total (m+1) f = f 0 + total m (fun i => f (i+1)) := by
  induction m with
  | zero => simp only [total, Rat.zero_add, Rat.add_zero]
  | succ m ih =>
    change total (m+1) f + f (m+1) = _
    rw [ih, Rat.add_assoc]; rfl

theorem sum_add (m : Nat) (f g : Nat → Rat) :
    total m (fun i => f i + g i) = total m f + total m g := by
  induction m with
  | zero => exact (Rat.zero_add _).symm
  | succ m ih => rw [total, ih, sum_last m f, sum_last m g]; grind

theorem sum_mul (m : Nat) (f : Nat → Rat) (a : Rat) :
    total m (fun i => f i * a) = total m f * a := by
  induction m with
  | zero => exact (Rat.zero_mul _).symm
  | succ m ih => rw [total, ih, sum_last m f, Rat.add_mul]

theorem mul_sum (m : Nat) (a : Rat) (f : Nat → Rat) :
    total m (fun i => a * f i) = a * total m f := by
  induction m with
  | zero => exact (Rat.mul_zero _).symm
  | succ m ih => rw [total, ih, sum_last m f, Rat.mul_add]

theorem sum_flip (k : Nat) (f : Nat → Nat → Rat) :
    total (k+1) (fun i => f (k-i) i) = total (k+1) (fun i => f i (k-i)) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [sum_head, sum_last (k+1) (fun i => f i (k+1-i)), Rat.add_comm (total _ _),
      Nat.sub_zero, Nat.sub_self]
    congr 1
    simp only [Nat.succ_sub_succ_eq_sub]
    rw [ih (fun i j => f i (j+1))]
    apply sum_congr; intro i hi; rw [Nat.succ_sub (Nat.le_of_lt_succ hi)]

/-- Reindex `0 ≤ i ≤ j ≤ k` by the inner index `i` and gap `l = j-i`. -/
theorem triangle (k : Nat) (f : Nat → Nat → Rat) :
    total (k+1) (fun j => total (j+1) (f j)) =
      total (k+1) (fun i => total (k-i+1) (fun l => f (l+i) i)) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have split : (fun j => total (j+1) (f j)) =
        fun j => f j 0 + total j (fun i => f j (i+1)) := funext fun j => sum_head j (f j)
    rw [split, sum_add, sum_head _ (fun j => total j (fun i => f j (i+1))), sum_empty,
      Rat.zero_add, ih (fun j i => f (j+1) (i+1)),
      sum_head _ (fun i => total (k+1-i+1) (fun l => f (l+i) i))]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.add_zero, Nat.add_succ]

/-- The coefficient of degree `k+1` uses only degrees `k-j ≤ k` of the reciprocal. -/
def scalarInv (d : Nat → Rat) : Nat → Rat
  | 0 => (d 0)⁻¹
  | k+1 => (-total (k+1) (fun j => scalarInv d (k-j) * d (j+1))) * (d 0)⁻¹
termination_by k => k
decreasing_by exact Nat.lt_succ_of_le (Nat.sub_le _ _)

theorem scalarInv_mul (d : Nat → Rat) (hd : d 0 ≠ 0) (k : Nat) :
    total (k+1) (fun i => scalarInv d i * d (k-i)) = if k = 0 then 1 else 0 := by
  rw [← sum_flip k (fun i j => scalarInv d i * d j)]
  cases k with
  | zero =>
    rw [total, total, Rat.zero_add, Nat.sub_zero, scalarInv, Rat.mul_comm,
      Rat.mul_inv_cancel _ hd]; rfl
  | succ k =>
    rw [sum_head, Nat.sub_zero, scalarInv, Rat.mul_assoc, Rat.mul_comm (d 0)⁻¹,
      Rat.mul_inv_cancel _ hd, Rat.mul_one]
    simp only [Nat.succ_sub_succ_eq_sub, ite_eq_right (Nat.succ_ne_zero k)]
    grind

#print axioms sum_flip
#print axioms triangle
#print axioms scalarInv_mul

end CCV.Slots.Recip
