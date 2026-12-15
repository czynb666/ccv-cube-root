import Init

namespace CCV.Words

/-- `q` is the corrected floor quotient. Increment at equality as well. -/
def roundNat (a b q : Nat) : Nat :=
  if b ≤ 2 * (a - q * b) then q + 1 else q

/-- The integer index of the selected point on the `1/g` grid for `x/b`. -/
def roundGrid (x : Int) (b g q : Nat) : Int :=
  let y := x * (g : Int)
  let n := roundNat y.natAbs b q
  if y < 0 then -(n : Int) else (n : Int)

/-- Absolute error after cross multiplication by `b*g`. -/
def gridError (x : Int) (b g : Nat) (k : Int) : Nat :=
  (x * (g : Int) - k * (b : Int)).natAbs

variable {a b g q W : Nat} {x k : Int}

private theorem quotient_decomp (hq : q = a / b) : q * b + a % b = a := by
  rw [hq, Nat.mul_comm, Nat.div_add_mod]

theorem roundNat_rem (hq : q = a / b) : a - q * b = a % b := by
  have := quotient_decomp hq
  omega

theorem roundNat_le (hb : 0 < b) (hq : q = a / b) : roundNat a b q ≤ a := by
  have h₁ := quotient_decomp hq
  have h₂ := Nat.le_mul_of_pos_right q hb
  unfold roundNat
  split <;> omega

theorem roundNat_eq_zero_iff (hq : q = a / b) : roundNat a b q = 0 ↔ 2 * a < b := by
  have h := quotient_decomp hq
  cases q with
  | zero =>
    simp only [roundNat, Nat.zero_mul, Nat.sub_zero]
    split <;> omega
  | succ q =>
    rw [Nat.succ_mul] at h
    unfold roundNat
    split <;> omega

/-- The strict upper endpoint selects the larger magnitude at a midpoint. -/
theorem roundNat_window (hb : 0 < b) (hq : q = a / b) :
    -(b : Int) ≤ 2 * ((a : Int) - (roundNat a b q : Int) * (b : Int)) ∧
    2 * ((a : Int) - (roundNat a b q : Int) * (b : Int)) < (b : Int) := by
  have hd := quotient_decomp hq
  have hr := Nat.mod_lt a hb
  rw [← Int.natCast_mul]
  unfold roundNat
  split
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  · omega

theorem roundNat_half (hb : 0 < b) (hq : q = a / b) :
    2 * ((a : Int) - (roundNat a b q : Int) * (b : Int)).natAbs ≤ b := by
  have := roundNat_window hb hq
  omega

theorem roundNat_optimal (hb : 0 < b) (hq : q = a / b) (m : Nat) :
    let e := fun i : Nat => ((a : Int) - (i : Int) * (b : Int)).natAbs
    e (roundNat a b q) ≤ e m ∧ (e (roundNat a b q) = e m → m ≤ roundNat a b q) := by
  have h := roundNat_window hb hq
  simp only [← Int.natCast_mul] at h ⊢
  rcases Nat.lt_trichotomy (roundNat a b q) m with hlt | he | hgt
  · have hs := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hs
    omega
  · subst m
    omega
  · have hs := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at hs
    omega

theorem roundNat_midpoint (hb : 0 < b) (hq : q = a / b) :
    2 * (a - q * b) = b ↔
    2 * ((a : Int) - (roundNat a b q : Int) * (b : Int)).natAbs = b ∧
      roundNat a b q = q + 1 := by
  have hd := quotient_decomp hq
  have hr := Nat.mod_lt a hb
  rw [← Int.natCast_mul]
  unfold roundNat
  split
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  · omega

theorem roundGrid_natAbs (x : Int) (b g q : Nat) :
    (roundGrid x b g q).natAbs = roundNat (x * (g : Int)).natAbs b q := by
  simp only [roundGrid]
  split <;> simp

theorem roundGrid_error (x : Int) (b g q : Nat) :
    gridError x b g (roundGrid x b g q) =
    (((x * (g : Int)).natAbs : Int) - (roundNat (x * (g : Int)).natAbs b q : Int) *
      (b : Int)).natAbs := by
  simp only [gridError, roundGrid]
  split
  · rw [Int.neg_mul]
    omega
  · omega

theorem roundGrid_half (hb : 0 < b) (hq : q = (x * (g : Int)).natAbs / b) :
    2 * gridError x b g (roundGrid x b g q) ≤ b := by
  rw [roundGrid_error]
  exact roundNat_half hb hq

theorem roundGrid_tie (hb : 0 < b) (hq : q = (x * (g : Int)).natAbs / b)
    (ht : 2 * ((x * (g : Int)).natAbs - q * b) = b) :
    (roundGrid x b g q).natAbs = q + 1 := by
  rw [roundGrid_natAbs]
  exact ((roundNat_midpoint hb hq).mp ht).2

/-- Taking magnitudes can only reduce the distance to an arbitrary competitor. -/
private theorem gridError_magnitude (x : Int) (b g : Nat) (k : Int) :
    (((x * (g : Int)).natAbs : Int) - (k.natAbs : Int) * (b : Int)).natAbs ≤
    gridError x b g k := by
  have h : ((k * (b : Int)).natAbs : Int) = (k.natAbs : Int) * (b : Int) := by
    simp [Int.natAbs_mul]
  rw [← h]
  unfold gridError
  omega

/-- Lexicographic optimum: least distance, then largest magnitude. -/
theorem roundGrid_optimal (hb : 0 < b) (hq : q = (x * (g : Int)).natAbs / b) (k : Int) :
    gridError x b g (roundGrid x b g q) ≤ gridError x b g k ∧
    (gridError x b g (roundGrid x b g q) = gridError x b g k →
      k.natAbs ≤ (roundGrid x b g q).natAbs) := by
  have hm := roundNat_optimal hb hq k.natAbs
  have hl := gridError_magnitude x b g k
  rw [roundGrid_natAbs, roundGrid_error]
  refine ⟨Nat.le_trans hm.1 hl, fun he => hm.2 (Nat.le_antisymm hm.1 ?_)⟩
  exact Nat.le_trans hl (Nat.le_of_eq he.symm)

theorem roundGrid_nearest (hb : 0 < b) (hq : q = (x * (g : Int)).natAbs / b) (k : Int) :
    gridError x b g (roundGrid x b g q) ≤ gridError x b g k :=
  (roundGrid_optimal hb hq k).1

/-- The distance between two grid points is bounded by the sum of their errors. -/
theorem gridError_gap (x : Int) (b g : Nat) (j k : Int) :
    (j - k).natAbs * b ≤ gridError x b g j + gridError x b g k := by
  have h : ((j - k) * (b : Int)).natAbs ≤ gridError x b g j + gridError x b g k := by
    rw [Int.sub_mul]
    unfold gridError
    omega
  simpa [Int.natAbs_mul] using h

theorem roundGrid_tie_away (hb : 0 < b) (hq : q = (x * (g : Int)).natAbs / b)
    (hne : k ≠ roundGrid x b g q)
    (he : gridError x b g k = gridError x b g (roundGrid x b g q)) :
    2 * gridError x b g k = b ∧ (roundGrid x b g q).natAbs = k.natAbs + 1 := by
  have hgap := gridError_gap x b g (roundGrid x b g q) k
  have hh := roundGrid_half hb hq
  have hm := (roundGrid_optimal hb hq k).2 he.symm
  have hd : (roundGrid x b g q - k).natAbs ≤ 1 := by
    apply Nat.le_of_mul_le_mul_right _ hb
    rw [Nat.one_mul]
    omega
  have hu : (roundGrid x b g q - k).natAbs = 1 := by omega
  rw [hu, Nat.one_mul] at hgap
  omega

theorem roundGrid_eq_of_strict (hb : 0 < b) (hq : q = (x * (g : Int)).natAbs / b)
    (hk : 2 * gridError x b g k < b) : roundGrid x b g q = k := by
  have hgap := gridError_gap x b g (roundGrid x b g q) k
  have hh := roundGrid_half hb hq
  have hd : (roundGrid x b g q - k).natAbs < 1 := by
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    rw [Nat.one_mul]
    omega
  omega

theorem roundGrid_exact (hb : 0 < b) (hq : q = (x * (g : Int)).natAbs / b)
    (hk : x * (g : Int) = k * (b : Int)) : roundGrid x b g q = k := by
  apply roundGrid_eq_of_strict hb hq
  simpa [gridError, hk] using hb

theorem roundGrid_neg (hb : 0 < b) (hq : q = (x * (g : Int)).natAbs / b) :
    roundGrid (-x) b g q = -roundGrid x b g q := by
  have h := roundNat_le hb hq
  simp only [roundGrid, Int.neg_mul, Int.natAbs_neg]
  split <;> split <;> omega

theorem roundGrid_nonneg (hx : 0 ≤ x) (b g q : Nat) : 0 ≤ roundGrid x b g q := by
  have h : 0 ≤ x * (g : Int) := Int.mul_nonneg hx (by omega)
  simp only [roundGrid]
  split <;> omega

theorem roundGrid_nonpos (hx : x ≤ 0) (hb : 0 < b) (hq : q = (x * (g : Int)).natAbs / b) :
    roundGrid x b g q ≤ 0 := by
  have h := roundGrid_nonneg (x := -x) (by omega) b g q
  rw [roundGrid_neg hb hq] at h
  omega

theorem roundGrid_eq_zero_iff (hq : q = (x * (g : Int)).natAbs / b) :
    roundGrid x b g q = 0 ↔ 2 * (x * (g : Int)).natAbs < b := by
  have h := roundNat_eq_zero_iff hq
  rw [← roundGrid_natAbs] at h
  omega

theorem roundGrid_sign (hb : 0 < b) (hq : q = (x * (g : Int)).natAbs / b) :
    (0 < roundGrid x b g q ↔ 0 < x ∧ b ≤ 2 * (x * (g : Int)).natAbs) ∧
    (roundGrid x b g q < 0 ↔ x < 0 ∧ b ≤ 2 * (x * (g : Int)).natAbs) := by
  have hz := roundGrid_eq_zero_iff hq
  have hp : 0 ≤ x → 0 ≤ roundGrid x b g q := fun h => roundGrid_nonneg h b g q
  have hn : x ≤ 0 → roundGrid x b g q ≤ 0 := fun h => roundGrid_nonpos h hb hq
  omega

theorem roundGrid_nat (a b g q : Nat) :
    roundGrid (a : Int) b g q = (roundNat (a * g) b q : Int) := by
  simp [roundGrid, ← Int.natCast_mul]
  omega

/-- Sign-magnitude words may retain the source sign bit even for zero. -/
theorem roundGrid_signMag (hb : 0 < b) (hq : q = a * g / b) (s : Bool) :
    roundGrid (if s then -(a : Int) else (a : Int)) b g q =
    if s then -(roundNat (a * g) b q : Int) else (roundNat (a * g) b q : Int) := by
  have hq' : q = ((a : Int) * (g : Int)).natAbs / b := by
    simpa [Int.natAbs_mul] using hq
  cases s
  · exact roundGrid_nat a b g q
  · exact (roundGrid_neg hb hq').trans (congrArg Neg.neg (roundGrid_nat a b g q))

/-- The subtraction is exact, with no unsigned wraparound. -/
theorem roundNat_floor (hb : 0 < b) (hq : q = a / b) :
    q * b ≤ a ∧ a - q * b < b := by
  have hd := quotient_decomp hq
  have hr := Nat.mod_lt a hb
  omega

/-- The unselected `q+1` may need a carry bit even though the result fits. -/
theorem roundNat_width (ha : a < 2^W) (hb : 0 < b) (hq : q = a / b) :
    q < 2^W ∧ q * b < 2^W ∧ a - q * b < 2^W ∧
    2 * (a - q * b) < 2^(W+1) ∧ q + 1 < 2^(W+1) ∧ roundNat a b q < 2^W := by
  have hd := (roundNat_floor hb hq).1
  have hq' := Nat.le_mul_of_pos_right q hb
  have hout := roundNat_le hb hq
  rw [Nat.pow_succ]
  omega

theorem roundNat_cross_width (ha : a < 2^W) (hbW : b < 2^W) (hq : q = a / b) :
    (q + 1) * b < 2^(W+1) ∧ roundNat a b q * b < 2^(W+1) := by
  have hd := quotient_decomp hq
  have hu : roundNat a b q ≤ q + 1 := by unfold roundNat; split <;> omega
  have hm := Nat.mul_le_mul_right b hu
  rw [Nat.succ_mul] at hm ⊢
  rw [Nat.pow_succ]
  omega

/-- Also allows an exact shift by `V` bits, i.e. `g = 2^V`. -/
theorem roundGrid_input_width {U V : Nat} (hx : x.natAbs < 2^U) (hg : g ≤ 2^V) :
    (x * (g : Int)).natAbs < 2^(U+V) := by
  rw [Nat.pow_add]
  have h : x.natAbs * g < 2^U * 2^V :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hg)
      (Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos (by decide)))
  simpa [Int.natAbs_mul] using h

theorem roundGrid_width (hx : x.natAbs < 2^W) (hg : g ≤ 2^W)
    (hb : 0 < b) (hbW : b < 2^W) (hq : q = (x * (g : Int)).natAbs / b) :
    (x * (g : Int)).natAbs < 2^(2*W) ∧
    (roundGrid x b g q).natAbs < 2^(2*W) ∧
    (roundGrid x b g q * (b : Int)).natAbs < 2^(2*W+1) ∧
    2 * gridError x b g (roundGrid x b g q) < 2^W := by
  rw [Nat.two_mul]
  have ha := roundGrid_input_width hx hg
  have hb' : b < 2^(W+W) :=
    Nat.lt_of_lt_of_le hbW (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨ha, ?_, ?_, Nat.lt_of_le_of_lt (roundGrid_half hb hq) hbW⟩
  · rw [roundGrid_natAbs]
    exact Nat.lt_of_le_of_lt (roundNat_le hb hq) ha
  · simpa [Int.natAbs_mul, roundGrid_natAbs] using (roundNat_cross_width ha hb' hq).2

-- On the half-integer grid the inputs ±7/4 are midpoints; -6/4 is exact.
example : roundGrid 7 4 2 3 = 4 := by decide
example : roundGrid (-7) 4 2 3 = -4 := by decide
example : roundGrid (-6) 4 2 3 = -3 := by decide
example : roundGrid (-1) 5 2 0 = 0 := by decide

-- Four-bit inputs with a five-bit doubled remainder or an unused carry.
example : roundNat 14 15 0 = 1 := by decide
example : roundNat 15 1 15 = 15 := by decide

#print axioms roundNat_optimal
#print axioms roundGrid_half
#print axioms roundGrid_nearest
#print axioms roundGrid_optimal
#print axioms roundGrid_tie
#print axioms roundGrid_tie_away
#print axioms roundGrid_exact
#print axioms roundGrid_sign
#print axioms roundGrid_signMag
#print axioms roundNat_width
#print axioms roundGrid_width

end CCV.Words
