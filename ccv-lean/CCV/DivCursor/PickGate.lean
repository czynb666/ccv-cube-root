import CCV.DivCursor.PickCore

namespace CCV.DivCursor
open Sharing BuildCursor.Post

private theorem pick_out (t : Nat) (test : Bus) (f : Nat → Bus) (k lo b : Nat) :
    (divPickB t test f k lo b).out =
      result (2^k) (chooseN t) (b+divPickN t k) pickRoot (f lo) := by
  cases k with
  | zero => rfl
  | succ k =>
    have h : ¬ 2^(k+1) < 2 := by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
    rw [divPickB, result, ite_eq_right h]
    simp only [seqB, divPickB_size, divPickN_succ, ← Nat.add_assoc, Nat.add_sub_cancel]
    rfl

/-- The first allocated subtree contains the higher logical indices. A hit
    at offset `a` spans `[lo+(T-a-2*u), lo+(T-a))`, split at `lo+(T-a-u)`. -/
theorem pick_law : PickLaw where
  out := pick_out
  gate := by
    intro k j u a r t hit hr test f lo b
    induction k generalizing j a lo b with
    | zero =>
      have hu : 0 < u := hit.1.symm ▸ Nat.two_pow_pos u.log2
      have := hit.2.2.1
      omega
    | succ k ih =>
      rw [divPickB]
      simp only [seqB, divPickB_size]
      rcases hit_succ_iff.mp hit with ⟨hl, hloc⟩ | ⟨hl, hrange, hloc, ha⟩ | ⟨hj, hu, ha⟩
      · have bound := hloc.2.2.1
        have index (v : Nat) (hv : v ≤ 2*u) :
            lo + 2^k + (2^k-a-v) = lo + (2^(k+1)-a-v) := by
          rw [Nat.pow_succ]; omega
        rw [ite_eq_left (show j*chooseN t+r < divPickN t k from lane_bound hl hr),
          ih hloc, index u (by omega), index (2*u) (Nat.le_refl _)]
      · let d := 2^k-1
        have shift : divPickN t k + (j-d)*chooseN t = j*chooseN t := by
          rw [divPickN, ← Nat.add_mul, Nat.add_sub_of_le hl]
        have lt : (j-d)*chooseN t+r < divPickN t k := lane_bound (by unfold d; omega) hr
        have base : b + divPickN t k + (j-d)*chooseN t = b+j*chooseN t := by
          rw [Nat.add_assoc, shift]
        have pos : j*chooseN t+r-divPickN t k = (j-d)*chooseN t+r := by omega
        have index : 2^k-(a-2^k) = 2^(k+1)-a := by rw [Nat.pow_succ]; omega
        rw [ite_eq_right (by omega), pos, ite_eq_left lt, ih hloc, base, index]
      · subst j u a
        have eq : 2*(2^k-1)*chooseN t = divPickN t k + divPickN t k := by
          rw [Nat.mul_assoc, Nat.two_mul]; rfl
        have hi : 2^(k+1)-0-2^k = 2^k := by rw [Nat.pow_succ]; omega
        have bot : 2^(k+1)-0-2*2^k = 0 := by rw [Nat.pow_succ]; omega
        rw [eq, ite_eq_right (by omega), ite_eq_right (by omega),
          show divPickN t k + divPickN t k + r - divPickN t k - divPickN t k = r by omega,
          pick_out, pick_out, hi, bot, Nat.add_zero, ← Nat.add_assoc b,
          show b + divPickN t k + divPickN t k - (2^k-1)*chooseN t = b + divPickN t k
            from Nat.add_sub_cancel _ _]

#print axioms pick_out
#print axioms pick_law

end CCV.DivCursor
