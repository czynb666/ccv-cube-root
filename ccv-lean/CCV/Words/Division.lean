import Init

namespace CCV.Words

/-- Integer numerator of the truncated reciprocal, with denominator `u^n`. -/
def geom (u z : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => u^n + z * geom u z n

variable {a b s l W u z n : Nat}

/-- The indexing in the explicit integer sum, including the empty sum. -/
theorem geom_sum (u z n : Nat) :
    geom u z n = ((List.range n).map fun i => z^i * u^(n-1-i)).sum := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, ih, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [Nat.pow_zero, Nat.one_mul, Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    induction List.range n with
    | nil => simp
    | cons i is ih' =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      rw [Nat.mul_add, ih', Nat.pow_succ, show n - (i+1) = n-1-i by omega]
      ac_rfl

theorem geom_identity (h : z ≤ u) (n : Nat) :
    (u - z) * geom u z n + z^n = u^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, Nat.mul_add, Nat.pow_succ z]
    calc
      _ = (u - z) * u^n + z * ((u - z) * geom u z n + z^n) := by
        rw [Nat.mul_add z]
        ac_rfl
      _ = u^(n+1) := by
        rw [ih, ← Nat.add_mul, Nat.sub_add_cancel h, Nat.pow_succ, Nat.mul_comm]

theorem geom_add (u z m n : Nat) :
    geom u z (m+n) = u^m * geom u z n + z^n * geom u z m := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    change geom u z (m+n+1) = u^m * geom u z (n+1) + z^(n+1) * geom u z m
    rw [geom, ih, Nat.pow_add, geom, Nat.pow_succ z]
    simp only [Nat.mul_add]
    ac_rfl

theorem geom_double (u z n : Nat) :
    geom u z (2*n) = (u^n + z^n) * geom u z n := by
  rw [Nat.two_mul, geom_add, Nat.add_mul]

theorem geom_le_pow (h : z < u) (n : Nat) : geom u z n ≤ u^n := by
  calc
    _ = 1 * geom u z n := (Nat.one_mul _).symm
    _ ≤ (u - z) * geom u z n := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (u - z) * geom u z n + z^n := Nat.le_add_right _ _
    _ = _ := geom_identity (Nat.le_of_lt h) n

theorem geom_scale (hbu : b ≤ u) (n : Nat) :
    b * geom u (u-b) n + (u-b)^n = u^n := by
  have hi := geom_identity (Nat.sub_le u b) n
  rwa [Nat.sub_sub_self hbu] at hi

/-- Strict integer deficit after clearing the power-of-two denominator. -/
theorem geom_deficit (ha : a < 2^l) (hu : 0 < u) (hz : 2*z ≤ u) :
    a * z^l < u^l := by
  by_cases h : z^l = 0
  · rw [h, Nat.mul_zero]
    exact Nat.pow_pos hu
  calc
    _ < 2^l * z^l := Nat.mul_lt_mul_of_pos_right ha (Nat.pos_of_ne_zero h)
    _ = (2*z)^l := (Nat.mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left hz l

/-- The sole division in the computation is a right shift by `s*l`. -/
def geomApprox (a b s l : Nat) : Nat :=
  a * geom (2^s) (2^s - b) l / 2^(s*l)

def geomDiv (a b s l : Nat) : Nat :=
  let q := geomApprox a b s l
  if (q+1)*b ≤ a then q+1 else q

theorem geomApprox_sum (a b s l : Nat) :
    geomApprox a b s l =
      a * ((List.range l).map fun i => (2^s - b)^i * 2^(s*(l-1-i))).sum / 2^(s*l) := by
  simp only [geomApprox, geom_sum, Nat.pow_mul]

theorem geom_scale_mul (hbu : b ≤ 2^s) (a l : Nat) :
    a * geom (2^s) (2^s-b) l * b + a * (2^s-b)^l = a * 2^(s*l) := by
  rw [Nat.mul_assoc a, Nat.mul_comm _ b, ← Nat.mul_add, geom_scale hbu, Nat.pow_mul]

/-- Even a short truncation never overestimates the quotient. -/
theorem geomApprox_mul_le (hbu : b ≤ 2^s) (a l : Nat) :
    geomApprox a b s l * b ≤ a := by
  let D := 2^(s*l)
  let p := a * geom (2^s) (2^s-b) l
  have hD : 0 < D := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right _ hD
  calc
    _ = p/D*D*b := by unfold geomApprox; dsimp only [p, D]; ac_rfl
    _ ≤ p*b := Nat.mul_le_mul_right b (Nat.div_mul_le_self p D)
    _ ≤ p*b + a * (2^s-b)^l := Nat.le_add_right _ _
    _ = _ := geom_scale_mul hbu a l

theorem geomApprox_bounds (ha : a < 2^l) (hb : 0 < b)
    (hbu : b ≤ 2^s) (hub : 2^s ≤ 2*b) :
    geomApprox a b s l * b ≤ a ∧ a < (geomApprox a b s l + 1 + 1)*b := by
  let D := 2^(s*l)
  let p := a * geom (2^s) (2^s - b) l
  let q := p / D
  have hD : 0 < D := Nat.pow_pos (by decide)
  have hdef : a * (2^s-b)^l < D := by
    dsimp only [D]
    rw [Nat.pow_mul]
    exact geom_deficit ha (Nat.pow_pos (by decide)) (by omega)
  refine ⟨geomApprox_mul_le hbu a l, ?_⟩
  have hp : p < (q+1)*D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self q)
  have hdb : D ≤ D*b := Nat.le_mul_of_pos_right D hb
  apply Nat.lt_of_mul_lt_mul_right (a := D)
  calc
    _ = p*b + a * (2^s-b)^l := (geom_scale_mul hbu a l).symm
    _ < (q+1)*D*b + D*b := Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right hp hb)
      (Nat.lt_of_lt_of_le hdef hdb)
    _ = (q+1+1)*b*D := by rw [← Nat.add_mul, ← Nat.succ_mul]; ac_rfl

theorem geomApprox_spec (ha : a < 2^l) (hb : 0 < b)
    (hbu : b ≤ 2^s) (hub : 2^s ≤ 2*b) :
    geomApprox a b s l ≤ a / b ∧ a / b ≤ geomApprox a b s l + 1 := by
  obtain ⟨hlo, hhi⟩ := geomApprox_bounds ha hb hbu hub
  exact ⟨(Nat.le_div_iff_mul_le hb).mpr hlo,
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).mpr hhi)⟩

theorem geomDiv_eq (ha : a < 2^l) (hb : 0 < b)
    (hbu : b ≤ 2^s) (hub : 2^s ≤ 2*b) : geomDiv a b s l = a / b := by
  obtain ⟨hlo, hhi⟩ := geomApprox_bounds ha hb hbu hub
  simp only [geomDiv]
  split
  · next h => exact (Nat.div_eq_of_lt_le h hhi).symm
  · next h => exact (Nat.div_eq_of_lt_le hlo (Nat.lt_of_not_ge h)).symm

def divShift (b : Nat) : Nat := b.log2 + 1

def divLength (W : Nat) : Nat := 2 ^ (W.log2 + 1)

theorem divShift_spec (hb : 0 < b) (hbW : b < 2^W) :
    1 ≤ divShift b ∧ divShift b ≤ W ∧ 2^(divShift b - 1) ≤ b ∧ b < 2^divShift b := by
  have hb0 := Nat.ne_of_gt hb
  exact ⟨Nat.succ_pos _, (Nat.log2_lt hb0).mpr hbW, Nat.log2_self_le hb0, Nat.lt_log2_self⟩

/-- Two comparisons select precisely the branch indexed by the leading bit. -/
theorem divShift_eq_iff (hb : 0 < b) :
    divShift b = s ↔ 2^(s-1) ≤ b ∧ b < 2^s := by
  have hb0 := Nat.ne_of_gt hb
  rw [← Nat.le_log2 hb0, ← Nat.log2_lt hb0, divShift]
  omega

/-- A fixed valid divisor for an inactive branch. -/
theorem divDummy_spec (hs : 1 ≤ s) (hsW : s ≤ W) :
    0 < 2^(s-1) ∧ 2^(s-1) < 2^W ∧ divShift (2^(s-1)) = s := by
  have hp : 0 < 2^(s-1) := Nat.pow_pos (by decide)
  refine ⟨hp, Nat.pow_lt_pow_right (by decide) (by omega), (divShift_eq_iff hp).mpr ?_⟩
  exact ⟨Nat.le_refl _, Nat.pow_lt_pow_right (by decide) (by omega)⟩

theorem divLength_spec (hW : 0 < W) :
    W < divLength W ∧ divLength W ≤ 2*W ∧ ∀ k : Nat, W < 2^k → divLength W ≤ 2^k := by
  have hW0 := Nat.ne_of_gt hW
  refine ⟨Nat.lt_log2_self, ?_, fun _ hk =>
    Nat.pow_le_pow_right (by decide) ((Nat.log2_lt hW0).mpr hk)⟩
  rw [divLength, Nat.pow_succ, Nat.mul_comm 2 W]
  exact Nat.mul_le_mul_right 2 (Nat.log2_self_le hW0)

theorem geomDiv_correct (ha : a < 2^W) (hb : 0 < b) (hbW : b < 2^W) :
    geomDiv a b (divShift b) (divLength W) = a / b := by
  obtain ⟨hs, hsW, _, hbu⟩ := divShift_spec hb hbW
  have hl := (divLength_spec (Nat.le_trans hs hsW)).1
  refine geomDiv_eq (Nat.lt_trans ha (Nat.pow_lt_pow_right (by decide) hl)) hb
    (Nat.le_of_lt hbu) ?_
  rw [divShift, Nat.pow_succ, Nat.mul_comm 2 b]
  exact Nat.mul_le_mul_right 2 (Nat.log2_self_le (Nat.ne_of_gt hb))

/-- A single padded width for the numerator, powers, doubling and correction. -/
def divBits (W : Nat) : Nat := W * (2*W) + W + 2

theorem divBits_le (hW : 0 < W) : divBits W ≤ 5 * (W*W) := by
  have h := Nat.le_mul_of_pos_right W hW
  rw [divBits, Nat.mul_left_comm W 2 W]
  omega

/-- Sufficient tree height for full double-width products, before narrowing. -/
theorem divBits_height {k : Nat} (hk : W ≤ 2^k) :
    2 * divBits W ≤ 2^(2*k+4) := by
  have hm := Nat.mul_le_mul hk hk
  have hp := Nat.two_pow_pos k
  have hl := Nat.le_mul_of_pos_right (2^k) hp
  rw [divBits, Nat.mul_left_comm W 2 W, Nat.pow_add, Nat.two_mul k, Nat.pow_add,
    show (2:Nat)^4 = 16 from rfl]
  omega

theorem divBits_gt (W : Nat) : W+1 < divBits W := by
  unfold divBits
  omega

theorem divBits_exp (hs : s ≤ W) (hn : n ≤ 2*W) : s*n + W + 1 < divBits W := by
  have h := Nat.mul_le_mul hs hn
  unfold divBits
  omega

theorem geom_width (ha : a < 2^W) (hb : 0 < b) (hbu : b ≤ 2^s)
    (hs : s ≤ W) (hn : n ≤ 2*W) :
    (2^s)^n < 2^divBits W ∧ (2^s-b)^n < 2^divBits W ∧
    geom (2^s) (2^s-b) n < 2^divBits W ∧
    a * geom (2^s) (2^s-b) n < 2^divBits W := by
  have hexp := divBits_exp hs hn
  have hu : (2^s)^n < 2^divBits W := by
    rw [← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hz := Nat.pow_le_pow_left (Nat.sub_le (2^s) b) n
  have hg := geom_le_pow (show 2^s-b < 2^s by omega) n
  refine ⟨hu, Nat.lt_of_le_of_lt hz hu, Nat.lt_of_le_of_lt hg hu, ?_⟩
  calc
    _ ≤ a * (2^s)^n := Nat.mul_le_mul_left a hg
    _ < 2^W * (2^s)^n := Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (Nat.two_pow_pos s))
    _ = 2^(s*n+W) := by rw [Nat.pow_add, Nat.pow_mul, Nat.mul_comm]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

/-- The unsquared sum is a separate temporary value in the doubling tree. -/
theorem geom_sum_width (hz : z ≤ 2^s) (hs : s ≤ W) (hn : n ≤ 2*W) :
    (2^s)^n + z^n < 2^divBits W := by
  have hexp := divBits_exp hs hn
  calc
    _ ≤ (2^s)^n + (2^s)^n := Nat.add_le_add_left (Nat.pow_le_pow_left hz n) _
    _ = 2^(s*n+1) := by rw [Nat.pow_succ, Nat.pow_mul, Nat.mul_two]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem geom_double_width (hb : 0 < b) (hbu : b ≤ 2^s) (hs : s ≤ W) (hn : 2*n ≤ 2*W) :
    (2^s)^n + (2^s-b)^n < 2^divBits W ∧
    (2^s)^n * (2^s)^n < 2^divBits W ∧
    (2^s-b)^n * (2^s-b)^n < 2^divBits W ∧
    ((2^s)^n + (2^s-b)^n) * geom (2^s) (2^s-b) n < 2^divBits W := by
  obtain ⟨hu, hz, hg, _⟩ := geom_width (Nat.two_pow_pos W) hb hbu hs hn
  rw [Nat.two_mul, Nat.pow_add] at hu hz
  rw [geom_double] at hg
  exact ⟨geom_sum_width (Nat.sub_le _ _) hs (by omega), hu, hz, hg⟩

theorem geom_step_width (hb : 0 < b) (hbu : b ≤ 2^s) (hs : s ≤ W) (hn : n+1 ≤ 2*W) :
    (2^s-b) * geom (2^s) (2^s-b) n < 2^divBits W ∧
    (2^s)^n + (2^s-b) * geom (2^s) (2^s-b) n < 2^divBits W := by
  have hg := (geom_width (Nat.two_pow_pos W) hb hbu hs hn).2.2.1
  rw [geom] at hg
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hg, hg⟩

/-- Even a rejected correction product needs only one extra bit. -/
theorem geomDiv_width (ha : a < 2^W) (hb : 0 < b) (hbu : b ≤ 2^s) (hs : s ≤ W) (l : Nat) :
    geomApprox a b s l < 2^W ∧ geomApprox a b s l + 1 < 2^(W+1) ∧
    (geomApprox a b s l + 1)*b < 2^(W+1) ∧ geomDiv a b s l < 2^W := by
  have hmul := geomApprox_mul_le hbu a l
  have hq := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hb) (Nat.lt_of_le_of_lt hmul ha)
  have hbw := Nat.le_trans hbu (Nat.pow_le_pow_right (by decide) hs)
  have hp : (geomApprox a b s l + 1)*b < 2^(W+1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ]
    omega
  refine ⟨hq, Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hb) hp, hp, ?_⟩
  simp only [geomDiv]
  split
  · next h => exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hb) (Nat.lt_of_le_of_lt h ha)
  · exact hq

#print axioms geom_identity
#print axioms geom_double
#print axioms geomApprox_sum
#print axioms geomApprox_spec
#print axioms geomDiv_eq
#print axioms divShift_eq_iff
#print axioms divDummy_spec
#print axioms divLength_spec
#print axioms geomDiv_correct
#print axioms divBits_le
#print axioms divBits_height
#print axioms geom_width
#print axioms geom_double_width
#print axioms geom_step_width
#print axioms geomDiv_width

end CCV.Words
