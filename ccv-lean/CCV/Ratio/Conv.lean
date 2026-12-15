import CCV.Ratio.Base

namespace CCV.Ratio

private theorem conv_zero (f g : Seq) : conv f g 0 = f 0 * g 0 := by
  rw [conv, rs_succ, rs_zero, Rat.zero_add]

private theorem conv_succ (f g : Seq) (n : Nat) :
    conv f g (n+1) = f 0 * g (n+1) + conv (fun i => f (i+1)) g n := by
  unfold conv
  rw [rs_head]
  simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]

theorem conv_unit (f : Seq) (k : Nat) : conv f unit k = f k := by
  induction k generalizing f with
  | zero => rw [conv_zero, show unit 0 = 1 from rfl, Rat.mul_one]
  | succ n ih =>
    rw [conv_succ, show unit (n+1) = 0 from rfl, Rat.mul_zero, Rat.zero_add, ih]

private theorem unit_conv (f : Seq) (k : Nat) : conv unit f k = f k := by
  have hz (n : Nat) : conv (fun _ => 0) f n = 0 := by
    induction n with
    | zero => rw [conv_zero, Rat.zero_mul]
    | succ n ih => rw [conv_succ, Rat.zero_mul, Rat.zero_add, ih]
  cases k with
  | zero => rw [conv_zero, show unit 0 = 1 from rfl, Rat.one_mul]
  | succ n =>
    rw [conv_succ, show unit 0 = 1 from rfl, Rat.one_mul,
      show (fun i => unit (i+1)) = (fun _ => 0) from rfl, hz, Rat.add_zero]

private theorem conv_linear (a : Rat) (f g x : Seq) (n : Nat) :
    conv (fun i => a * f i + g i) x n = a * conv f x n + conv g x n := by
  unfold conv
  rw [← rs_mul, ← rs_add]
  apply rs_congr
  intro i _
  rw [Rat.add_mul, Rat.mul_assoc]

-- Peeling the first coefficient reduces associativity to the shifted left input.
theorem conv_assoc (f g x : Seq) (k : Nat) :
    conv (conv f g) x k = conv f (conv g x) k := by
  induction k generalizing f with
  | zero => simp only [conv_zero, Rat.mul_assoc]
  | succ n ih =>
    rw [conv_succ, conv_zero, conv_succ f (conv g x), ← ih, conv_succ g x]
    simp only [conv_succ, conv_linear, Rat.mul_add, Rat.mul_assoc, Rat.add_assoc]

private theorem pow_split (a : Rat) {i k : Nat} (hi : i ≤ k) :
    a^k = a^i * a^(k-i) := by
  induction hi with
  | refl => rw [Nat.sub_self, Rat.pow_zero, Rat.mul_one]
  | @step k h ih => rw [Nat.succ_sub h, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]

theorem conv_scaled (f g : Seq) (k : Nat) :
    conv (scaled f) (scaled g) k = scaled (conv f g) k := by
  unfold scaled conv
  rw [← rs_mul]
  apply rs_congr
  intro i hi
  rw [pow_split (1/2) (Nat.le_of_lt_succ hi), Rat.mul_assoc, ← Rat.mul_assoc (f i),
    Rat.mul_comm (f i), Rat.mul_assoc, Rat.mul_assoc]

variable {B : Nat} {c d : Seq}

-- At degree n+1 the two endpoints are d (n+1) and c (n+1).
private theorem recip_step_iff (hc : c 0 = 1) (hd : d 0 = 1) (n : Nat) :
    d (n+1) = -c (n+1) - rs n (fun i => c (i+1) * d (n-i)) ↔
      conv c d (n+1) = unit (n+1) := by
  rw [conv_succ, hc, Rat.one_mul, conv, rs_succ, Nat.sub_self, hd, Rat.mul_one,
    show unit (n+1) = 0 from rfl]
  grind

theorem recip_iff_conv (hc : c 0 = 1) :
    Recip B c d ↔ ∀ k, k ≤ B → conv c d k = unit k := by
  constructor
  · rintro ⟨hd, hr⟩ k hk
    cases k with
    | zero => rw [conv_zero, hc, hd, Rat.one_mul]; rfl
    | succ n => exact (recip_step_iff hc hd n).mp (hr n hk)
  · intro h
    have hd := h 0 (Nat.zero_le _)
    rw [conv_zero, hc, Rat.one_mul] at hd
    exact ⟨hd, fun n hn => (recip_step_iff hc hd n).mpr (h (n+1) hn)⟩

theorem conv_inverse (hc : c 0 = 1) (hd : Recip B c d) (x : Seq) (k : Nat) (hk : k ≤ B) :
    conv (scaled c) (conv (scaled d) x) k = x k := by
  rw [← conv_assoc]
  refine Eq.trans ?_ (unit_conv x k)
  apply rs_congr
  intro i hi
  have hiB := Nat.le_trans (Nat.le_of_lt_succ hi) hk
  rw [conv_scaled, scaled, (recip_iff_conv hc).mp hd i hiB]
  cases i with
  | zero => rw [Rat.pow_zero, Rat.one_mul]
  | succ i => rw [show unit (i+1) = 0 from rfl, Rat.mul_zero]

theorem recip_neg (B : Nat) : Recip B pos neg := by
  apply (recip_iff_conv (show pos 0 = 1 from rfl)).mpr
  intro k _
  cases k with
  | zero => rw [conv_zero, show pos 0 = 1 from rfl, Rat.one_mul, neg, Rat.pow_zero]; rfl
  | succ n =>
    have tail : (fun i => pos (i+1)) = unit := by funext i; simp [pos, unit]
    rw [conv_succ, tail, unit_conv, show pos 0 = 1 from rfl, Rat.one_mul,
      show unit (n+1) = 0 from rfl]
    unfold neg
    rw [Rat.pow_succ]
    grind

#print axioms conv_unit
#print axioms conv_assoc
#print axioms conv_scaled
#print axioms recip_iff_conv
#print axioms conv_inverse
#print axioms recip_neg

end CCV.Ratio
