import CCV.Words.ProductsTree

namespace CCV.Words

variable {h t w n i d k : Nat} {plus : Word → Word → Word}

private def shiftedRow (i : Nat) (x : Word) (b : Expr) : Word := fun j =>
  if i ≤ j then .and (x (j - i)) b else .lit false

/-- Row `i` has `i` low zeros, `w` ANDs with multiplier bit `i`, then zeros. -/
def shiftedPartial (w i : Nat) (x y : Word) : Word :=
  Wire.low (i + w) (shiftedRow i x (y i))

private theorem row_low (ρ : Nat → Bool) (x : Word) (b : Expr) {j : Nat} (hj : j ≤ i) :
    val ρ j (shiftedRow i x b) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [val, ih (by omega)]
    simp [shiftedRow, show ¬ i ≤ j by omega, Expr.eval]

private theorem row_high (ρ : Nat → Bool) (x : Word) (b : Expr) (i w : Nat) :
    val ρ w (fun j => shiftedRow i x b (i + j)) = val ρ w x * (b.eval ρ).toNat := by
  induction w with
  | zero => simp [val]
  | succ w ih =>
    rw [val, ih, val]
    cases hb : b.eval ρ <;> simp [shiftedRow, Expr.eval, hb]

theorem val_shiftedPartial (ρ : Nat → Bool) (hi : i < w) (x y : Word) :
    val ρ (2 * w) (shiftedPartial w i x y) = val ρ w x * (2 ^ i * ((y i).eval ρ).toNat) := by
  rw [shiftedPartial, Wire.low_val, Nat.min_eq_left (by omega : i + w ≤ 2 * w),
    Wire.split_val, row_low ρ x (y i) (Nat.le_refl i), row_high, Nat.zero_add, Nat.mul_left_comm]

theorem shallow_shiftedPartial {x y : Word} (hi : i < w) (hx : Shallow w x d)
    (hy : Shallow w y d) : Shallow (2 * w) (shiftedPartial w i x y) (d + 1) := by
  apply Wire.low_depth
  intro j hj
  unfold shiftedRow
  split
  · have ha := hx (j - i) (by omega)
    have hb := hy i hi
    simp only [Expr.depth]
    omega
  · exact Nat.zero_le _

theorem sum_shiftedPartial (ρ : Nat → Bool) (x y : Word) (hn : n ≤ w) :
    natSum n (fun i => val ρ (2 * w) (shiftedPartial w i x y)) = val ρ w x * val ρ n y := by
  induction n with
  | zero => simp [natSum_zero, val]
  | succ n ih => rw [natSum_succ, ih (by omega), val_shiftedPartial ρ hn, val, Nat.mul_add]

theorem mulVal_lt (ρ : Nat → Bool) (x y : Word) (w : Nat) :
    val ρ w x * val ρ w y < 2 ^ (2 * w) := by
  rw [Nat.two_mul, Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt (val_lt ρ w y)))
    (Nat.mul_lt_mul_of_pos_right (val_lt ρ w x) (Nat.two_pow_pos w))

def mulWord (plus : Word → Word → Word) (h w : Nat) (x y : Word) : Word :=
  sumTree plus h w (fun i => shiftedPartial w i x y)

theorem val_mulWord (ρ : Nat → Bool) (ha : AddsAt plus (2 * w)) (hw : w ≤ 2 ^ h) (x y : Word) :
    val ρ (2 * w) (mulWord plus h w x y) = val ρ w x * val ρ w y := by
  rw [mulWord, val_sumTree ρ ha hw, sum_shiftedPartial ρ x y (Nat.le_refl w),
    Nat.mod_eq_of_lt (mulVal_lt ρ x y w)]

theorem shallow_mulWord {x y : Word} (ha : AddDepthAt plus (2 * w) k)
    (hx : Shallow w x d) (hy : Shallow w y d) :
    Shallow (2 * w) (mulWord plus h w x y) (d + 1 + h * k) :=
  shallow_sumTree ha (fun _ hi => shallow_shiftedPartial hi hx hy)

def dotWord (plus : Word → Word → Word) (h t w n : Nat) (x y : Nat → Word) : Word :=
  sumWide plus t (2 * w) n (fun i => mulWord plus h w (x i) (y i))

theorem val_dotWord (ρ : Nat → Bool) (hm : AddsAt plus (2 * w)) (hs : AddsAt plus (2 * w + t))
    (hw : w ≤ 2 ^ h) (hn : n ≤ 2 ^ t) (x y : Nat → Word) :
    val ρ (2 * w + t) (dotWord plus h t w n x y) =
      natSum n (fun i => val ρ w (x i) * val ρ w (y i)) := by
  rw [dotWord, val_sumWide ρ hs hn]
  simp only [val_mulWord ρ hm hw]

theorem shallow_dotWord {x y : Nat → Word} (hm : AddDepthAt plus (2 * w) k)
    (hs : AddDepthAt plus (2 * w + t) k) (hx : ∀ i, i < n → Shallow w (x i) d)
    (hy : ∀ i, i < n → Shallow w (y i) d) :
    Shallow (2 * w + t) (dotWord plus h t w n x y) (d + 1 + h * k + t * k) :=
  shallow_sumWide hs (fun i hi => shallow_mulWord hm (hx i hi) (hy i hi))

#print axioms val_mulWord
#print axioms shallow_mulWord
#print axioms val_dotWord
#print axioms shallow_dotWord

end CCV.Words
