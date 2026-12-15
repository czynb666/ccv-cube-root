import CCV.MixedCoefficients.ArithmeticTree

namespace CCV.MixedCoefficients
open MixedSeries MixedBridge Words Series MixedDag

variable {n i b W : Nat} {f : Nat → Fraction}

/-- A product with one factor replaced; at `z = 1` this skips the selected denominator. -/
def replacedProd (n : Nat) (f : Nat → Fraction) (i z : Nat) :=
  natProd n (fun j => if j = i then z else (f j).den)

def crossTerms (n : Nat) (f : Nat → Fraction) : IVec :=
  fun i => (f i).num * (replacedProd n f i 1 : Int)

private theorem prod_before (hi : n ≤ i) (f : Nat → Fraction) (z : Nat) :
    replacedProd n f i z = natProd n (fun j => (f j).den) := by
  unfold replacedProd
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natProd_succ, natProd_succ, ih (by omega), ite_eq_right (show n ≠ i by omega)]

theorem replacedProd_eq (hi : i < n) (f : Nat → Fraction) (z : Nat) :
    replacedProd n f i z = z * replacedProd n f i 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = i
    · subst i
      have h := prod_before (Nat.le_refl n) f
      unfold replacedProd at h ⊢
      rw [natProd_succ, natProd_succ, h, h, ite_eq_left rfl, ite_eq_left rfl, Nat.mul_one,
        Nat.mul_comm]
    · have h := ih (by omega)
      unfold replacedProd at h ⊢
      rw [natProd_succ, natProd_succ, h, ite_eq_right e, ite_eq_right e, Nat.mul_assoc]

private theorem crossTerms_prefix (n : Nat) (f : Nat → Fraction) :
    isum n (crossTerms (n+1) f) = isum n (crossTerms n f) * (f n).den := by
  suffices ∀ m, m ≤ n →
      isum m (crossTerms (n+1) f) = isum m (crossTerms n f) * (f n).den from
    this n (Nat.le_refl _)
  intro m hm
  induction m with
  | zero => rw [isum, isum, Int.zero_mul]
  | succ m ih =>
    rw [isum, isum, ih (by omega), Int.add_mul]
    simp only [crossTerms, replacedProd, natProd_succ, ite_eq_right (show n ≠ m by omega),
      Int.natCast_mul, Int.mul_assoc]

/-- No division or cancellation: even the numerator agrees as an integer. -/
theorem frs_num (n : Nat) (f : Nat → Fraction) :
    (frs n f).num = isum n (crossTerms n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [frs, isum, crossTerms_prefix]
    have h := prod_before (Nat.le_refl n) f 1
    unfold replacedProd at h
    simp only [fadd, ih, frs_den, crossTerms, replacedProd, natProd_succ, h, ite_true, Nat.mul_one]

theorem frs_eq_products (n : Nat) (f : Nat → Fraction) :
    frs n f = ⟨isum n (crossTerms n f), natProd n (fun i => (f i).den)⟩ := by
  rw [← frs_num, ← frs_den]

theorem fsum_eq_products (s : Fin n → Fraction) (f : Nat → Fraction)
    (h : ∀ i : Fin n, s i = f i.val) :
    fsum s = ⟨isum n (crossTerms n f), natProd n (fun i => (f i).den)⟩ := by
  rw [fsum_eq_frs s f h, frs_eq_products]

theorem replacedProd_bound (h : ∀ i, i < n → ShortEntry b (f i)) (i : Nat)
    {z : Nat} (hz : z ≤ 2^b) : replacedProd n f i z ≤ 2^(b*n) := by
  apply prod_bound
  intro j hj
  split
  · exact hz
  · exact (h j hj).2

theorem crossTerms_bound (h : ∀ i, i < n → ShortEntry b (f i)) :
    SmallVec n (b*n) (crossTerms n f) := by
  intro i hi
  rw [crossTerms, Int.natAbs_mul, Int.natAbs_natCast, ← replacedProd_eq hi]
  exact replacedProd_bound h i (h i hi).1

theorem crossTerms_fits (h : ∀ i, i < n → ShortEntry b (f i)) (hw : (b+1)*n+2 ≤ W) :
    SumFits W n (crossTerms n f) := by
  rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (b*n)] at hw
  exact (crossTerms_bound h).sumFits hw

#print axioms frs_num
#print axioms frs_eq_products
#print axioms fsum_eq_products
#print axioms replacedProd_bound
#print axioms crossTerms_bound
#print axioms crossTerms_fits

end CCV.MixedCoefficients
