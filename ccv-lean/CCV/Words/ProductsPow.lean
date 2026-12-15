import CCV.Words.Gates

namespace CCV.Words

variable {h t u w n d k : Nat} {plus : Word → Word → Word} {f : Nat → Word}

def natProd (n : Nat) (f : Nat → Nat) : Nat := natSteps Nat.mul 1 n f

theorem natProd_zero (f : Nat → Nat) : natProd 0 f = 1 := rfl

theorem natProd_succ (n : Nat) (f : Nat → Nat) :
    natProd (n + 1) f = natProd n f * f n := rfl

theorem natProd_const (n a : Nat) : natProd n (fun _ => a) = a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natProd_succ, ih, Nat.pow_succ]

/-- Each node constructs a double-width product, then passes on its low `w` bits. -/
def prodTree (plus : Word → Word → Word) (h t w n : Nat) (f : Nat → Word) : Word :=
  wordTree (mulWord plus h w) (Wire.unitAt 0) t n f

private theorem unit_mod (ρ : Nat → Bool) (w : Nat) :
    val ρ w (Wire.unitAt 0) = 1 % 2 ^ w := by
  rw [Wire.unit_val]
  cases w with
  | zero => simp
  | succ w =>
    have h : 1 < 2 ^ (w + 1) := by
      rw [Nat.pow_succ]
      have := Nat.two_pow_pos w
      omega
    simp [Nat.mod_eq_of_lt h]

theorem val_prodTree (ρ : Nat → Bool) (ha : AddsAt plus (2 * w)) (hw : w ≤ 2 ^ h)
    (hn : n ≤ 2 ^ t) (f : Nat → Word) :
    val ρ w (prodTree plus h t w n f) = natProd n (fun i => val ρ w (f i)) % 2 ^ w := by
  unfold prodTree natProd
  apply val_wordTree ρ Nat.one_mul Nat.mul_one Nat.mul_assoc _ (unit_mod ρ w) _ hn
  · exact fun a b => (Nat.mul_mod a b (2 ^ w)).symm
  · intro x y
    rw [Wire.narrow ρ _ (show w ≤ 2 * w by omega), val_mulWord ρ ha hw]

theorem shallow_prodTree (ha : AddDepthAt plus (2 * w) k)
    (hf : ∀ i, i < n → Shallow w (f i) d) :
    Shallow w (prodTree plus h t w n f) (d + t * (1 + h * k)) := by
  apply shallow_wordTree (Wire.unit_depth 0) _ hf
  intro a x y hx hy
  rw [← Nat.add_assoc]
  exact fun i hi => shallow_mulWord (h := h) ha hx hy i (by omega)

private theorem natProd_le_pow {g : Nat → Nat} (hg : ∀ i, i < n → g i < 2 ^ w) :
    natProd n g ≤ 2 ^ (w * n) := by
  induction n with
  | zero => simp [natProd_zero]
  | succ n ih =>
    rw [natProd_succ, Nat.mul_succ, Nat.pow_add]
    exact Nat.mul_le_mul (ih (fun i hi => hg i (Nat.lt_succ_of_lt hi)))
      (Nat.le_of_lt (hg n (Nat.lt_succ_self n)))

/-- One bit is needed for an empty product. Nonempty products fit in `w * n` bits. -/
theorem natProd_fits {g : Nat → Nat} (hp : 0 < u) (hu : w * n ≤ u)
    (hg : ∀ i, i < n → g i < 2 ^ w) : natProd n g < 2 ^ u := by
  cases n with
  | zero =>
    rw [natProd_zero]
    exact Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hp)
  | succ n =>
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) hu)
    rw [natProd_succ, Nat.mul_succ, Nat.pow_add]
    have h := natProd_le_pow (n := n) (g := g) (fun i hi => hg i (Nat.lt_succ_of_lt hi))
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h)
      (Nat.mul_lt_mul_of_pos_left (hg n (Nat.lt_succ_self n)) (Nat.two_pow_pos (w * n)))

/-- Each input is zero-extended to the same working width `u`. -/
def prodWide (plus : Word → Word → Word) (h t u w n : Nat) (f : Nat → Word) : Word :=
  prodTree plus h t u n (fun i => Wire.low w (f i))

theorem val_prodWide (ρ : Nat → Bool) (ha : AddsAt plus (2 * u)) (hu : u ≤ 2 ^ h)
    (hn : n ≤ 2 ^ t) (hp : 0 < u) (hw : w * n ≤ u) (f : Nat → Word) :
    val ρ u (prodWide plus h t u w n f) = natProd n (fun i => val ρ w (f i)) := by
  rw [prodWide, val_prodTree ρ ha hu hn]
  have he : natProd n (fun i => val ρ u (Wire.low w (f i))) =
      natProd n (fun i => val ρ w (f i)) := by
    cases n with
    | zero => rfl
    | succ n =>
      rw [Nat.mul_succ] at hw
      simp only [Wire.low_val, Nat.min_eq_left (show w ≤ u by omega)]
  rw [he]
  exact Nat.mod_eq_of_lt (natProd_fits hp hw (fun i _ => val_lt ρ w (f i)))

theorem shallow_prodWide (ha : AddDepthAt plus (2 * u) k)
    (hf : ∀ i, i < n → Shallow w (f i) d) :
    Shallow u (prodWide plus h t u w n f) (d + t * (1 + h * k)) :=
  shallow_prodTree ha (fun i hi => Wire.low_depth _ (hf i hi))

theorem val_prodWide_const (ρ : Nat → Bool) (ha : AddsAt plus (2 * u)) (hu : u ≤ 2 ^ h)
    (hn : n ≤ 2 ^ t) (hp : 0 < u) (hw : w * n ≤ u) (x : Word) :
    val ρ u (prodWide plus h t u w n (fun _ => x)) = val ρ w x ^ n := by
  rw [val_prodWide ρ ha hu hn hp hw, natProd_const]

/-- The low four bits are `1000` or `1001`, not a precomputed power. -/
private def scaleBase (b : Bool) : Word := fun i =>
  if i = 0 then .lit b else Wire.unitAt 3 i

def scaleHeight (j : Nat) : Nat := (2 * (4 * j + 1)).log2 + 1

private theorem scaleHeight_spec (j : Nat) : 2 * (4 * j + 1) ≤ 2 ^ scaleHeight j :=
  Nat.le_of_lt Nat.lt_log2_self

/-- `b = true` builds the numerator of `(9/8)^j`, `false` the denominator. -/
def scalePower (j : Nat) (b : Bool) : Word :=
  let H := scaleHeight j
  prodWide (add H) H H (4 * j + 1) 4 j (fun _ => scaleBase b)

theorem val_scalePower (ρ : Nat → Bool) (j : Nat) (b : Bool) :
    val ρ (4 * j + 1) (scalePower j b) = (8 + b.toNat) ^ j := by
  have ht := scaleHeight_spec j
  rw [scalePower, val_prodWide_const ρ (Bits.adds ht) (by omega) (by omega) (by omega) (by omega)]
  cases b <;> rfl

theorem shallow_scalePower (j : Nat) (b : Bool) :
    let H := scaleHeight j
    Shallow (4 * j + 1) (scalePower j b) (H * (1 + H * (2 * H + 4))) := by
  have hb : Shallow 4 (scaleBase b) 0 := by
    intro i _
    unfold scaleBase
    split <;> exact Nat.le_refl _
  have hd := shallow_prodWide (h := scaleHeight j) (t := scaleHeight j)
    (n := j) (f := fun _ => scaleBase b) (Bits.addsDepth (scaleHeight_spec j)) (fun _ _ => hb)
  rw [Nat.zero_add] at hd
  exact hd

#print axioms val_prodTree
#print axioms shallow_prodTree
#print axioms val_prodWide
#print axioms shallow_prodWide
#print axioms val_prodWide_const
#print axioms val_scalePower
#print axioms shallow_scalePower

end CCV.Words
