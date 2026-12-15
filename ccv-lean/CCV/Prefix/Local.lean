import CCV.Prefix.Merge
import CCV.Prefix.Transfer
import CCV.Prefix.Window

namespace CCV.Prefix

variable {H : Nat → Nat} {a b t M n : Nat} {xs U : List Nat}

/-- The gap parameter may refer to the original lower slot, before it increased. -/
theorem transfer_energy (old : ∀ j, top (a :: b :: U) j ≤ H j) (width : a ≤ b + t)
    (c k : Nat) :
    energy H ((a+c) :: (b-c) :: U) 1 k ≤ c * (t + 2*c) ∧
    energy H ((a+c) :: (b-c) :: U) 3 k ≤ c * (t + 2*c)^3 := by
  let ys := (a+c) :: (b-c) :: U
  have w := window_energy (z := rank ys) (h := rise H ys) (lo := b-c) (hi := a+c) (c := c)
    (fun _ hi => rank_anti ys hi) (fun _ hi hp => (transfer_contact old hi hp).2) k
  have bound : a + c - (b - c) ≤ t + 2*c := by omega
  rw [Nat.pow_one] at w
  exact ⟨Nat.le_trans w.1 (Nat.mul_le_mul_left c bound),
    Nat.le_trans w.2 (Nat.mul_le_mul_left c (Nat.pow_le_pow_left bound 3))⟩

theorem transfer_grow (old : ∀ j, top (a :: b :: U) j ≤ H j) (c i : Nat) :
    update H ((a+c) :: (b-c) :: U) i ≤ H i + c := by
  cases i with
  | zero => simp [update]
  | succ i =>
    by_cases h : 0 < rise H ((a+c) :: (b-c) :: U) (i+1)
    · have e := (transfer_contact (i := i+1) old (Nat.succ_pos i) h).2.1
      unfold rise at e
      omega
    · unfold rise at h
      omega

theorem bump_grow (old : ∀ j, top (xs ++ U) j ≤ H j) (short : xs.length ≤ 4) (i : Nat) :
    update H (xs.map (· + 2) ++ U) i ≤ H i + 8 := by
  have h := top_bump xs U i
  have := old i
  unfold update
  omega

/-- A single window also handles all ranks of the final simultaneous increase. -/
theorem bump_energy_raw (old : ∀ j, top (xs ++ U) j ≤ H j) (short : xs.length ≤ 4)
    {B : Nat} (cap : top (xs.map (· + 2) ++ U) 1 ≤ B) (k : Nat) :
    energy H (xs.map (· + 2) ++ U) 1 k ≤ 8 * B ∧
    energy H (xs.map (· + 2) ++ U) 3 k ≤ 8 * B^3 := by
  let ys := xs.map (· + 2) ++ U
  have w := window_energy (z := rank ys) (h := rise H ys) (lo := 0) (hi := B) (c := 8)
    (fun _ hi => rank_anti ys hi) (by
      intro i hi _
      refine ⟨?_, Nat.le_trans (rank_anti_of_le ys (Nat.le_refl 1) hi) ?_, Nat.zero_le _⟩
      · have h : update H ys i ≤ H i + 8 := bump_grow old short i
        unfold rise; omega
      · simpa [rank, ys] using cap) k
  rw [Nat.sub_zero, Nat.pow_one] at w
  exact w

theorem bump_constants (scale : 4096 * n^3 ≤ M) :
    8 * (8*M*n) ≤ M^2 ∧ 8 * (8*M*n)^3 ≤ M^4 := by
  constructor
  · have hn : n ≤ n^3 := by
      cases n with
      | zero => decide
      | succ n => simpa using (Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ 3 by decide))
    calc
      8 * (8*M*n) = 64*n*M := by rw [Nat.mul_right_comm 8 M n, ← Nat.mul_assoc, ← Nat.mul_assoc]
      _ ≤ M * M := Nat.mul_le_mul_right M (by omega)
      _ = M^2 := by rw [Nat.pow_succ, Nat.pow_one]
  · calc
      8 * (8*M*n)^3 = 4096*n^3*M^3 := by
        rw [Nat.mul_right_comm 8 M n, Nat.mul_pow, Nat.mul_pow, ← Nat.mul_assoc, ← Nat.mul_assoc]
      _ ≤ M * M^3 := Nat.mul_le_mul_right _ scale
      _ = M^4 := by rw [Nat.pow_succ M 3, Nat.mul_comm]

theorem bump_energy (old : ∀ j, top (xs ++ U) j ≤ H j) (short : xs.length ≤ 4)
    (cap : top (xs.map (· + 2) ++ U) 1 ≤ 8*M*n) (scale : 4096*n^3 ≤ M) (k : Nat) :
    energy H (xs.map (· + 2) ++ U) 1 k ≤ M^2 ∧
    energy H (xs.map (· + 2) ++ U) 3 k ≤ M^4 := by
  have h := bump_energy_raw old short cap k
  have b := bump_constants scale
  exact ⟨Nat.le_trans h.1 b.1, Nat.le_trans h.2 b.2⟩

#print axioms transfer_energy
#print axioms transfer_grow
#print axioms bump_grow
#print axioms bump_energy_raw
#print axioms bump_constants
#print axioms bump_energy

end CCV.Prefix
