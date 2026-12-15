import CCV.Defect.Range

namespace CCV.Mantissa
open Defect

/-- Store the signed exponent `e` as the unsigned word `k = e + j`. -/
def Rep (B j k n : Nat) (x : Rat) : Prop :=
  k ≤ 2*j ∧ 2^(B-1) ≤ n ∧ n < 2^B ∧
    x = (n : Rat) * (Defect.sigPow ((k : Int) - j) / (2 : Rat)^(B-1))

def expWidth (j : Nat) : Nat := (2*j).log2 + 1
def alignWidth (B j : Nat) : Nat := B + 2*j

variable {B j k n : Nat} {x : Rat}

theorem Rep.stored (h : Rep B j k n x) : Stored B j x := by
  obtain ⟨hk, hn⟩ := h
  exact ⟨(k : Int) - j, n, by omega, by omega, hn⟩

theorem stored_iff_rep : Stored B j x ↔ ∃ k n, Rep B j k n x := by
  constructor
  · rintro ⟨e, n, hl, hu, hn, hn', he⟩
    refine ⟨(e + j).toNat, n, by omega, hn, hn', ?_⟩
    rw [show ((e + j).toNat : Int) - j = e by omega]
    exact he
  · rintro ⟨k, n, h⟩
    exact h.stored

theorem Rep.fit (h : Rep B j k n x) : k < 2^expWidth j ∧ n < 2^B :=
  ⟨Nat.lt_of_le_of_lt h.1 Nat.lt_log2_self, h.2.2.1⟩

theorem Rep.n_pos (h : Rep B j k n x) : 0 < n :=
  Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h.2.1

theorem Rep.pos (h : Rep B j k n x) : 0 < x := by
  rw [h.2.2.2, Rat.div_def]
  exact Rat.mul_pos (Rat.natCast_pos.mpr h.n_pos)
    (Rat.mul_pos (sigPow_pos _) (Rat.inv_pos.mpr (Rat.pow_pos (by decide))))

theorem Rep.align_pos (h : Rep B j k n x) : 0 < n * 2^k :=
  Nat.mul_pos h.n_pos (Nat.two_pow_pos _)

theorem align_lt_of_bounds (hk : k ≤ 2*j) (hn : n < 2^B) : n * 2^k < 2^alignWidth B j := by
  rw [alignWidth, Nat.pow_add]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hn (Nat.two_pow_pos k))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk))

theorem Rep.align_lt (h : Rep B j k n x) : n * 2^k < 2^alignWidth B j :=
  align_lt_of_bounds h.1 h.fit.2

/-- The aligned integer is determined by the two input words, not an extra witness. -/
theorem Rep.align (h : Rep B j k n x) : x * (2 : Rat)^(B-1+j) = ((n * 2^k : Nat) : Rat) := by
  have hp : (2 : Rat)^(B-1+j) = (2 : Rat)^(B-1) * (2 : Rat)^j := by
    rw [← sigPow_nat, ← sigPow_nat, ← sigPow_nat, Int.natCast_add, sigPow_add]
  rw [h.2.2.2, hp, ← Rat.mul_assoc, Rat.mul_assoc (n : Rat),
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide))), Rat.mul_assoc,
    Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat, ← sigPow_nat j,
    ← sigPow_add, Int.sub_add_cancel, sigPow_nat]

#print axioms stored_iff_rep
#print axioms Rep.fit
#print axioms Rep.pos
#print axioms Rep.align_pos
#print axioms Rep.align_lt
#print axioms Rep.align

end CCV.Mantissa
