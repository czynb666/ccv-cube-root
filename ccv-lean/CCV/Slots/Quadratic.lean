import CCV.Slots.Inverse

namespace CCV.Slots

open CCV.Ball CCV.Spin CCV.Spin.Coordinates CCV.Slots.Recip

variable {n L m : Nat} {V : Type} [Space V]

def jordanCoeff (C F : Nat → Mat n) (k : Nat) : Mat n :=
  matSum (fun i => jordan (C (k-i)) (F i)) k

theorem jordan_test (R : Rep n V) (C F : Nat → Mat n) (k : Nat) (t u : V) :
    ip t (R.op (jordanCoeff C F k) u) =
      (1/2) * (mulTest R C F k t u + mulTest R C F k u t) := by
  rw [jordanCoeff, ip_matSum, mulTest, mulTest, ← sum_add, ← mul_sum]
  apply sum_congr; intro i _
  rw [R.op_jordan, ip_smul_right, ip_add_right, R.op_sa (F i) t,
    R.op_sa (C (k-i)) u, ip_symm (R.op (F i) t)]

theorem jordan_inverse (hn : 2 ≤ n) (C : Nat → Mat n) (hd : det (C 0) ≠ 0) (k : Nat) :
    jordanCoeff C (invCoeff C) k = constCoeff (scalar 1) k := by
  let R := concrete hn
  apply R.op_injective hn; funext u; apply R.ext; intro t
  rw [jordan_test, mulTest_invCoeff R C hd, mulTest_invCoeff R C hd, ip_symm u t, constCoeff]
  split
  · rw [R.op_one]; grind
  · rw [R.op_scalar, ip_smul_right]; grind

theorem invCoeff_step (hn : 2 ≤ n) (C : Nat → Mat n) (ha : (C 0).a ≠ 0)
    (hd : det (C 0) ≠ 0) (k : Nat) :
    invCoeff C (k+1) = linv (C 0) (scl (-1)
      (matSum (fun i => jordan (C (k+1-i)) (invCoeff C i)) k)) := by
  have h := jordan_inverse hn C hd (k+1)
  rw [jordanCoeff, matSum, Nat.sub_self, constCoeff, ite_eq_right (Nat.succ_ne_zero _)] at h
  have neg {A B : Mat n} (h : add A B = scalar 0) : scl (-1) A = B := by
    apply Mat.ext
    · have e := congrArg Mat.a h
      simp only [add, scalar, scl] at e ⊢; grind
    · intro i; have e := congrArg (fun X => X.z i) h
      simp only [add, scalar, scl, Four.plus, Four.scale] at e ⊢; grind
  rw [neg h, Solve.linv_left ha hd]

theorem Recip.matSum_eq {k : Nat} {F H : Nat → Mat n} (h : ∀ i, i ≤ k → F i = H i) :
    matSum F k = matSum H k := by
  induction k with
  | zero => exact h 0 (Nat.le_refl _)
  | succ k ih => rw [matSum, matSum, ih (fun i hi => h i (by omega)), h _ (Nat.le_refl _)]

namespace Table

theorem ext_coeff {a b : Table L m} (h : ∀ k, k ≤ L → a.coeff k = b.coeff k) : a = b := by
  funext i
  have ht := h i.val (Nat.le_of_lt_succ i.isLt)
  rw [coeff_in _ (Nat.le_of_lt_succ i.isLt), coeff_in _ (Nat.le_of_lt_succ i.isLt)] at ht
  exact (encode_decode (a i)).symm.trans ((congrArg encode ht).trans (encode_decode (b i)))

/-- At positive order k+1 the term i=0 uses the exact old parent inverse.
    The factors containing the unknown output are all of order at most k. -/
def rhs (a b : Table L m) (k : Nat) : Mat (m+1) :=
  linv (a.coeff 0) (scl (-1) (matSum (fun i =>
    jordan (a.coeff (k+1-i)) (if i = 0 then inv (a.coeff 0) else b.coeff i)) k))

def Equation (a b : Table L m) (y : Data m) : Prop :=
  b.coeff 0 = decode y ∧ ∀ k, k < L → b.coeff (k+1) = rhs a b k

theorem frozen_equation (hn : 2 ≤ m+1) (a : Table L m) (y : Data m)
    (ha : (a.coeff 0).a ≠ 0) (hd : det (a.coeff 0) ≠ 0) :
    Equation a (a.inverse.freeze y) y := by
  refine ⟨freeze_zero .., ?_⟩
  intro k hk
  rw [freeze_pos _ _ _ (Nat.succ_pos _), inverse_coeff _ hk, invCoeff_step hn _ ha hd, rhs]
  apply congrArg (linv _); apply congrArg (scl _)
  apply matSum_eq; intro i hi
  by_cases he : i = 0
  · subst i; rw [ite_eq_left rfl, invCoeff_zero]
  · rw [ite_eq_right he, freeze_pos _ _ i (by omega), inverse_coeff _ (by omega)]

theorem equation_unique {a b c : Table L m} {y : Data m} (h : Equation a b y)
    (h' : Equation a c y) : b = c := by
  have same (i : Nat) (hi : i ≤ L) : b.coeff i = c.coeff i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      cases i with
      | zero => exact h.1.trans h'.1.symm
      | succ k =>
        rw [h.2 k hi, h'.2 k hi, rhs, rhs]
        apply congrArg (linv _); apply congrArg (scl _)
        apply matSum_eq; intro i hi'
        rw [ih i (by omega) (by omega)]
  exact ext_coeff same

theorem equation_iff (hn : 2 ≤ m+1) {a b : Table L m} {y : Data m}
    (ha : (a.coeff 0).a ≠ 0) (hd : det (a.coeff 0) ≠ 0) :
    Equation a b y ↔ b = a.inverse.freeze y := by
  have h := frozen_equation hn a y ha hd
  exact ⟨fun hb => equation_unique hb h, fun e => e.symm ▸ h⟩

end Table

#print axioms jordan_test
#print axioms jordan_inverse
#print axioms invCoeff_step
#print axioms Table.frozen_equation
#print axioms Table.equation_unique
#print axioms Table.equation_iff

end CCV.Slots
