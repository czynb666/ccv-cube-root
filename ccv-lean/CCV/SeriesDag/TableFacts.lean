import CCV.SeriesDag.Base

namespace CCV.SeriesDag.Table
open Series

variable {B m n i a : Nat} {g : Nat → Row} {w : IVec}

/-- Padding only the first operand suffices: the second index saturates at zero. -/
theorem pad_conv (C : IMat) (a i : Nat) (hn : n ≤ B) :
    isum B (fun l => (if l < n then C a (l+1) else 0) * C i (n-l)) =
      isum n (iconv C a i n) := by
  induction hn with
  | refl =>
    have eq (k : Nat) (hk : k ≤ n) :
        isum k (fun l => (if l < n then C a (l+1) else 0) * C i (n-l)) =
          isum k (iconv C a i n) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [isum, ih (by omega), ite_eq_left (show k < n from hk), isum, iconv]
    exact eq n (Nat.le_refl n)
  | @step k hk ih =>
    rw [isum, ih, ite_eq_right (Nat.not_lt_of_le hk), Int.zero_mul, Int.add_zero]

def invTerms (r : Row) (C : IMat) (i n : Nat) : IVec := fun a =>
  if isInv r a then isum n (iconv C a i n) else 0

private theorem single (m a : Nat) (f : IVec) :
    isum m (fun j => if a = j then f j else 0) = if a < m then f a else 0 := by
  induction m with
  | zero => simp [isum]
  | succ m ih =>
    rw [isum, ih]
    by_cases h : a = m
    · subst a; simp
    · rw [ite_eq_right h, Int.add_zero]
      split <;> split <;> first | rfl | omega

private theorem zeros (m : Nat) : isum m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [isum, ih, Int.add_zero]

def invVal (C : IMat) (i n : Nat) : Row → Int
  | .inv a => isum n (iconv C a i n)
  | _ => 0

theorem inv_sum (C : IMat) (n : Nat) {r : Row} (hr : r.earlier i) (hi : i < m) :
    isum m (invTerms r C i n) = invVal C i n r := by
  cases r with
  | plus | minus | avg => exact zeros m
  | inv a =>
    have ha : a < m := Nat.lt_trans hr hi
    unfold invTerms
    simp only [isInv, decide_eq_true_eq]
    rw [single m a (fun j => isum n (iconv C j i n)), ite_eq_left ha]
    rfl

def plusVal (B m n : Nat) : Int := if n = 0 then radix ((n+1)*B*m) else 0
def minusVal (B m n : Nat) : Int := (-1:Int)^(n+1) * radix ((n+1)*B*m)

theorem rhs_eq (C : IMat) (B n : Nat) (ht : Topo m g) (hi : i < m) :
    (if isPlus (g i) then plusVal B m n else if isMinus (g i) then minusVal B m n
      else 0 - isum m (invTerms (g i) C i n)) = irhs B m g C n i := by
  rw [inv_sum C n (ht i hi) hi, Int.zero_sub]
  unfold irhs
  cases g i <;> rfl

theorem inv_fits (ht : Topo m g) (ho : NoOverflow B m g w) (hn : n < B) (hi : i < m) :
    let s := isum m (invTerms (g i) (itable B m g w n) i n)
    Signed (width B m) s ∧ Signed (width B m) (0 - s) := by
  have hv := ho.right n hn i hi
  have hr := ht i hi
  dsimp only
  rw [inv_sum _ _ hr hi, Int.zero_sub]
  cases h : g i with
  | plus | minus | avg => exact ⟨signed_zero _, signed_zero _⟩
  | inv a =>
    rw [h] at hr
    unfold irhs at hv
    rw [h] at hv
    exact ⟨(ho.convolution n hn i hi a (Nat.lt_trans hr hi)).total, hv⟩

private theorem unit_fit {k : Nat} (hk : k ≤ B) (m : Nat) :
    Signed (width B m) (radix (k*B*m)) ∧ Signed (width B m) (-radix (k*B*m)) := by
  have hp := col_le hk m
  have h : radix (k*B*m) < radix (width B m - 1) := Int.ofNat_lt.mpr
    (Nat.pow_lt_pow_right (by decide) (by unfold width; omega))
  have h0 : 0 ≤ radix (k*B*m) := Int.ofNat_le.mpr (Nat.zero_le _)
  unfold Signed
  omega

theorem one_fit (B m : Nat) : Signed (width B m) 1 := by
  simpa [radix] using (unit_fit (Nat.zero_le B) m).1

theorem plus_fit (m : Nat) (hn : n < B) : Signed (width B m) (plusVal B m n) := by
  unfold plusVal
  split
  · exact (unit_fit hn m).1
  · exact signed_zero _

theorem minus_fit (m : Nat) (hn : n < B) : Signed (width B m) (minusVal B m n) := by
  have alt (k : Nat) : (-1:Int)^k = 1 ∨ (-1:Int)^k = -1 := by
    induction k with
    | zero => exact .inl (Int.pow_zero _)
    | succ k ih =>
      rw [Int.pow_succ]
      rcases ih with h | h <;> rw [h] <;> decide
  unfold minusVal
  rcases alt (n+1) with h | h
  · rw [h, Int.one_mul]; exact (unit_fit hn m).1
  · rw [h, Int.neg_mul, Int.one_mul]; exact (unit_fit hn m).2

end CCV.SeriesDag.Table
