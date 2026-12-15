import CCV.MixedCoefficients.Core

namespace CCV.MixedCoefficients
open MixedSeries MixedBridge

variable {b c : Nat} {u v : Fraction} {x y : Rat}

theorem Good.zero (b : Nat) : Good b fzero 0 :=
  ⟨⟨Nat.zero_lt_one, by simp [fzero]⟩, Nat.zero_le _, Nat.two_pow_pos b⟩

theorem Good.one (b : Nat) : Good b fone 1 :=
  ⟨⟨Nat.zero_lt_one, by simp [fone]⟩, Nat.two_pow_pos b, Nat.two_pow_pos b⟩

theorem Good.nat (n : Nat) : Good n (fnat n) (n : Rat) :=
  ⟨⟨Nat.zero_lt_one, by simp [fnat, Rat.intCast_natCast]⟩,
    by simpa only [fnat, Int.natAbs_natCast] using (Nat.le_of_lt Nat.lt_two_pow_self : n ≤ 2^n),
    Nat.two_pow_pos n⟩

theorem Good.mono (hx : Good b u x) (h : b ≤ c) : Good c u x := by
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) h
  exact ⟨hx.rep, Nat.le_trans hx.small.1 he, Nat.le_trans hx.small.2 he⟩

theorem Good.neg (hx : Good b u x) : Good b (fneg u) (-x) := by
  refine ⟨⟨hx.rep.1, ?_⟩, ?_, hx.small.2⟩
  · simp only [fneg, Rat.intCast_neg, ← hx.rep.2]; grind
  · simpa only [fneg, Int.natAbs_neg] using hx.small.1

theorem Good.add (hx : Good b u x) (hy : Good c v y) :
    Good (b+c+1) (fadd u v) (x+y) := by
  refine ⟨⟨Nat.mul_pos hx.rep.1 hy.rep.1, ?_⟩, ?_, ?_⟩
  · simp only [fadd, Rat.natCast_mul, Rat.intCast_add, Rat.intCast_mul,
      Rat.intCast_natCast, ← hx.rep.2, ← hy.rep.2]
    grind
  · have h₁ : (u.num * (v.den : Int)).natAbs ≤ 2^(b+c) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.pow_add]
      exact Nat.mul_le_mul hx.small.1 hy.small.2
    have h₂ : (v.num * (u.den : Int)).natAbs ≤ 2^(b+c) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.add_comm b c, Nat.pow_add]
      exact Nat.mul_le_mul hy.small.1 hx.small.2
    simp only [fadd, Nat.pow_succ]; omega
  · refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ (b+c)))
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hx.small.2 hy.small.2

theorem Good.sub (hx : Good b u x) (hy : Good c v y) :
    Good (b+c+1) (fsub u v) (x-y) := by
  rw [show x-y = x + -y by grind]
  exact hx.add hy.neg

theorem Good.mul (hx : Good b u x) (hy : Good c v y) :
    Good (b+c) (fmul u v) (x*y) := by
  refine ⟨⟨Nat.mul_pos hx.rep.1 hy.rep.1, ?_⟩, ?_, ?_⟩
  · simp only [fmul, Rat.natCast_mul, Rat.intCast_mul, ← hx.rep.2, ← hy.rep.2]; grind
  · rw [fmul, Int.natAbs_mul, Nat.pow_add]
    exact Nat.mul_le_mul hx.small.1 hy.small.1
  · rw [Nat.pow_add]
    exact Nat.mul_le_mul hx.small.2 hy.small.2

theorem Good.inv (hx : Good b u x) : Good b (finv u) x⁻¹ := by
  have he := hx.rep.2
  unfold finv
  split
  next hz =>
    rw [hz, Rat.intCast_zero] at he
    have h0 : x = 0 := by
      have hd := Rat.ne_of_gt (Rat.natCast_pos.mpr hx.rep.1)
      rw [← Rat.mul_one x, ← Rat.mul_inv_cancel _ hd, ← Rat.mul_assoc, he, Rat.zero_mul]
    rw [h0, show (0 : Rat)⁻¹ = 0 by decide +kernel]
    exact Good.zero b
  next hz =>
    have hn : x ≠ 0 := by
      intro h
      rw [h, Rat.zero_mul] at he
      exact hz (Int.le_antisymm
        (Rat.intCast_le_intCast.mp (by rw [Rat.intCast_zero, he]; exact Rat.le_refl))
        (Rat.intCast_le_intCast.mp (by rw [Rat.intCast_zero, he]; exact Rat.le_refl)))
    have hi : x⁻¹ * (u.num : Rat) = (u.den : Rat) := by
      rw [← he, ← Rat.mul_assoc, Rat.mul_comm x⁻¹, Rat.mul_inv_cancel _ hn, Rat.one_mul]
    refine ⟨⟨show 0 < u.num.natAbs by omega, ?_⟩, ?_, hx.small.1⟩
    · dsimp only
      rw [← Rat.intCast_natCast u.num.natAbs]
      split
      · rw [show (u.num.natAbs : Int) = -u.num by omega, Rat.intCast_neg, Rat.intCast_neg,
          Rat.intCast_natCast, ← hi]; grind
      · rw [show (u.num.natAbs : Int) = u.num by omega, Rat.intCast_natCast, hi]
    · dsimp only
      split <;> simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hx.small.2

theorem Good.div (hx : Good b u x) (hy : Good c v y) :
    Good (b+c) (fdiv u v) (x/y) := by
  rw [Rat.div_def]
  exact hx.mul hy.inv

theorem good_sumOn {n : Nat} {f : Fin n → Fraction} {x : Fin n → Rat}
    (h : ∀ i, Good b (f i) (x i)) (is : List (Fin n)) :
    Good ((b+1)*is.length) (fsumOn f is) (Four.sumOn x is) := by
  induction is with
  | nil => exact Good.zero _
  | cons i is ih =>
    rw [List.length_cons, Nat.mul_succ, fsumOn, Four.sumOn]
    exact ((h i).add ih).mono (by omega)

theorem good_sum {n : Nat} {f : Fin n → Fraction} {x : Fin n → Rat}
    (h : ∀ i, Good b (f i) (x i)) : Good ((b+1)*n) (fsum f) (Four.sum x) := by
  simpa only [List.length_finRange, fsum, Four.sum] using good_sumOn h (List.finRange n)

theorem good_rs {t : Nat} {f : Nat → Fraction} {x : Nat → Rat}
    (h : ∀ i, i < t → Good b (f i) (x i)) : Good ((b+1)*t) (frs t f) (Series.rs t x) := by
  induction t with
  | zero => exact Good.zero _
  | succ t ih =>
    rw [Nat.mul_succ, frs, Series.rs_succ]
    have ht := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    exact (ht.add (h t (Nat.lt_succ_self t))).mono (by omega)

#print axioms Good.zero
#print axioms Good.one
#print axioms Good.nat
#print axioms Good.mono
#print axioms Good.neg
#print axioms Good.add
#print axioms Good.sub
#print axioms Good.mul
#print axioms Good.inv
#print axioms Good.div
#print axioms good_sum
#print axioms good_rs

end CCV.MixedCoefficients
