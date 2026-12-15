import CCV.Slots.Core
import CCV.Slots.RecipScalar
import CCV.Spin.PlaneCoord

namespace CCV.Slots

open CCV.Ball CCV.Spin

variable {n : Nat} {V : Type} [Space V]

namespace Recip

def polar (A B : Mat n) : Rat := A.a * B.a - dot A.z B.z

def detCoeff (C : Nat → Mat n) (k : Nat) : Rat :=
  total (k+1) (fun j => polar (C (k-j)) (C j))

theorem detCoeff_zero (C : Nat → Mat n) : detCoeff C 0 = det (C 0) := by
  rw [detCoeff, total, total, Rat.zero_add]; rfl

theorem ip_hat_pair (R : Rep n V) (A B : Mat n) (t u : V) :
    ip t (R.op A (R.op (hat B) u)) + ip t (R.op B (R.op (hat A) u)) =
      (polar A B + polar A B) * ip t u := by
  rw [R.op_sa A t, R.op_sa B t, R.op_hat, R.op_hat]
  simp only [polar, Rep.op, ip_add_left, ip_smul_left, ip_sub_right, ip_smul_right,
    R.sa A.z t u, R.sa B.z t u]
  have h := R.ip_clifford A.z B.z t u
  grind

/-- The two ordered cross terms are paired by reversing the coefficient index. -/
theorem mulTest_hat (R : Rep n V) (C : Nat → Mat n) (k : Nat) (t u : V) :
    mulTest R C (fun j => hat (C j)) k t u = detCoeff C k * ip t u := by
  let f (i j : Nat) := ip t (R.op (C i) (R.op (hat (C j)) u))
  have h : total (k+1) (fun j => f (k-j) j) + total (k+1) (fun j => f j (k-j)) =
      (detCoeff C k + detCoeff C k) * ip t u := by
    rw [← sum_add, detCoeff, ← sum_add, ← sum_mul]
    apply sum_congr; intro j _
    exact ip_hat_pair R (C (k-j)) (C j) t u
  rw [← sum_flip k f] at h
  change total (k+1) (fun j => f (k-j) j) = _
  grind

def matSum (F : Nat → Mat n) : Nat → Mat n
  | 0 => F 0
  | j+1 => add (matSum F j) (F (j+1))

theorem matSum_centered (F : Nat → Mat n) {k : Nat} (h : ∀ j, j ≤ k → Centered (F j)) :
    Centered (matSum F k) := by
  induction k with
  | zero => exact h 0 (Nat.le_refl _)
  | succ k ih => exact (ih fun j hj => h j (by omega)).add (h _ (Nat.le_refl _))

theorem ip_matSum (R : Rep n V) (F : Nat → Mat n) (k : Nat) (t u : V) :
    ip t (R.op (matSum F k) u) = total (k+1) (fun i => ip t (R.op (F i) u)) := by
  induction k with
  | zero => rw [matSum, total, total, Rat.zero_add]
  | succ k ih => rw [matSum, R.op_add, ip_add_right, ih]; rfl

def withScalar (F : Nat → Mat n) (r : Nat → Rat) (j : Nat) : Mat n :=
  matSum (fun i => scl (r i) (F (j-i))) j

/-- Pull a scalar series out of a tested product without exchanging the operators. -/
theorem mulTest_withScalar (R : Rep n V) (C F : Nat → Mat n) (r : Nat → Rat)
    (k : Nat) (t u : V) : mulTest R C (withScalar F r) k t u =
      total (k+1) (fun i => r i * mulTest R C F (k-i) t u) := by
  let f (j i : Nat) := r i * ip t (R.op (C (k-j)) (R.op (F (j-i)) u))
  calc
    _ = total (k+1) (fun j => total (j+1) (f j)) := by
      rw [mulTest]
      apply sum_congr; intro j _
      rw [R.op_sa (C (k-j)), withScalar, ip_matSum]
      apply sum_congr; intro i _
      dsimp only [f]
      rw [R.op_scl, ip_smul_right, R.op_sa (C (k-j)) t]
    _ = _ := by
      rw [triangle]
      apply sum_congr; intro i _
      rw [mulTest, ← mul_sum]
      apply sum_congr; intro l _
      dsimp only [f]
      rw [Nat.add_sub_cancel, show k - (l+i) = k-i-l by omega]

end Recip

open Recip

/-- Coefficients of the formal adjugate times the scalar reciprocal determinant. -/
def invCoeff (C : Nat → Mat n) : Nat → Mat n :=
  withScalar (fun j => hat (C j)) (scalarInv (detCoeff C))

theorem invCoeff_zero (C : Nat → Mat n) : invCoeff C 0 = inv (C 0) := by
  rw [invCoeff, withScalar, matSum, scalarInv, detCoeff_zero]; rfl

theorem invCoeff_centered (C : Nat → Mat n) {k : Nat} (h : ∀ j, j ≤ k → Centered (C j)) :
    Centered (invCoeff C k) := by
  rw [invCoeff, withScalar]
  apply matSum_centered; intro i _
  exact (h _ (Nat.sub_le k i)).hat.scl _

theorem mulTest_invCoeff (R : Rep n V) (C : Nat → Mat n) (hc : det (C 0) ≠ 0)
    (k : Nat) (t u : V) :
    mulTest R C (invCoeff C) k t u = if k = 0 then ip t u else 0 := by
  have hd : detCoeff C 0 ≠ 0 := by rw [detCoeff_zero]; exact hc
  rw [invCoeff, mulTest_withScalar]
  simp only [mulTest_hat, ← Rat.mul_assoc, sum_mul, scalarInv_mul _ hd]
  split <;> simp only [Rat.one_mul, Rat.zero_mul]

#print axioms Recip.ip_hat_pair
#print axioms Recip.mulTest_hat
#print axioms Recip.mulTest_withScalar
#print axioms invCoeff_zero
#print axioms invCoeff_centered
#print axioms mulTest_invCoeff

end CCV.Slots
