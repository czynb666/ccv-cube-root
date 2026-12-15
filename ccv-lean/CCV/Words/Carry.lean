import CCV.Words.Base

namespace CCV.Words

/-- An interval represents the carry map `c ↦ g ∨ (p ∧ c)`. -/
structure CarryMap where
  g : Expr
  p : Expr

namespace CarryMap

def neutral : CarryMap := ⟨.lit false, .lit true⟩

def bit (a b : Expr) : CarryMap := ⟨.and a b, .xor a b⟩

/-- The low interval acts first. -/
def join (lo hi : CarryMap) : CarryMap :=
  ⟨.or hi.g (.and hi.p lo.g), .and hi.p lo.p⟩

def feed (m : CarryMap) (c : Expr) : Expr := .or m.g (.and m.p c)

def run (ρ : Nat → Bool) (m : CarryMap) (c : Bool) : Bool :=
  m.g.eval ρ || (m.p.eval ρ && c)

theorem run_join (ρ : Nat → Bool) (lo hi : CarryMap) (c : Bool) :
    (join lo hi).run ρ c = hi.run ρ (lo.run ρ c) := by
  simp only [join, run, Expr.eval]
  cases hi.g.eval ρ <;> cases hi.p.eval ρ <;> simp

/-- A complete binary tree on `[start,start+2^h)`, padded past the prefix `n`. -/
def tree (x y : Word) (n : Nat) : Nat → Nat → CarryMap
  | 0, start => if start < n then bit (x start) (y start) else neutral
  | h + 1, start => join (tree x y n h start) (tree x y n h (start + 2 ^ h))

/-- Serial semantics, not part of the circuit. -/
def ripple (ρ : Nat → Bool) (x y : Word) (c : Bool) : Nat → Bool
  | 0 => c
  | i + 1 => ((x i).eval ρ && (y i).eval ρ) ||
      (((x i).eval ρ ^^ (y i).eval ρ) && ripple ρ x y c i)

theorem run_tree (ρ : Nat → Bool) (x y : Word) (c : Bool) (n h start : Nat) :
    (tree x y n h start).run ρ (ripple ρ x y c (min n start)) =
      ripple ρ x y c (min n (start + 2 ^ h)) := by
  induction h generalizing start with
  | zero =>
    rw [tree, Nat.pow_zero]
    split
    next hs =>
      rw [Nat.min_eq_right (Nat.le_of_lt hs), Nat.min_eq_right hs, ripple]
      rfl
    next hs =>
      rw [Nat.min_eq_left (by omega : n ≤ start), Nat.min_eq_left (by omega : n ≤ start + 1)]
      simp [run, neutral, Expr.eval]
  | succ h ih =>
    rw [tree, run_join, ih start, ih (start + 2 ^ h), Nat.pow_succ]
    rw [show start + 2 ^ h + 2 ^ h = start + 2 ^ h * 2 by omega]

theorem depth_tree {n d : Nat} {x y : Word} (hx : Shallow n x d) (hy : Shallow n y d)
    (h start : Nat) :
    (tree x y n h start).g.depth ≤ d + 2 * h + 1 ∧
    (tree x y n h start).p.depth ≤ d + 2 * h + 1 := by
  induction h generalizing start with
  | zero =>
    rw [tree]
    split
    next hs =>
      have ha := hx start hs
      have hb := hy start hs
      simp only [bit, Expr.depth]
      omega
    next => simp [neutral, Expr.depth]
  | succ h ih =>
    obtain ⟨gl, pl⟩ := ih start
    obtain ⟨gh, ph⟩ := ih (start + 2 ^ h)
    rw [tree]
    simp only [join, Expr.depth]
    omega

end CarryMap

/-- The carry *into* bit `n`, computed from bits strictly below `n`. -/
def carry (h n : Nat) (x y : Word) (c : Expr) : Expr :=
  (CarryMap.tree x y n h 0).feed c

def addC (h : Nat) (x y : Word) (c : Expr) : Word :=
  fun i => .xor (.xor (x i) (y i)) (carry h i x y c)

def add (h : Nat) (x y : Word) : Word := addC h x y (.lit false)

theorem eval_carry_ripple (ρ : Nat → Bool) {n h : Nat} (hn : n ≤ 2 ^ h)
    (x y : Word) (c : Expr) :
    (carry h n x y c).eval ρ = CarryMap.ripple ρ x y (c.eval ρ) n := by
  have he := CarryMap.run_tree ρ x y (c.eval ρ) n h 0
  rw [Nat.min_zero, CarryMap.ripple, Nat.zero_add, Nat.min_eq_left hn] at he
  exact he

theorem depth_carry {n d : Nat} {x y : Word} {c : Expr} (h : Nat)
    (hx : Shallow n x d) (hy : Shallow n y d) (hc : c.depth ≤ d) :
    (carry h n x y c).depth ≤ d + 2 * h + 3 := by
  obtain ⟨hg, hp⟩ := CarryMap.depth_tree hx hy h 0
  simp only [carry, CarryMap.feed, Expr.depth]
  omega

theorem shallow_addC {w d : Nat} {x y : Word} {c : Expr} (h : Nat)
    (hx : Shallow w x d) (hy : Shallow w y d) (hc : c.depth ≤ d) :
    Shallow w (addC h x y c) (d + 2 * h + 4) := by
  intro i hi
  have hx' : Shallow i x d := fun j hj => hx j (Nat.lt_trans hj hi)
  have hy' : Shallow i y d := fun j hj => hy j (Nat.lt_trans hj hi)
  have hc' := depth_carry h hx' hy' hc
  have ha := hx i hi
  have hb := hy i hi
  simp only [addC, Expr.depth]
  omega

theorem shallow_add {w h d : Nat} {x y : Word} (_hw : w ≤ 2 ^ h)
    (hx : Shallow w x d) (hy : Shallow w y d) :
    Shallow w (add h x y) (d + 2 * h + 4) :=
  shallow_addC h hx hy (Nat.zero_le d)

private theorem weighted_bit (m : Nat) (a b c : Bool) :
    m * ((a ^^ b) ^^ c).toNat + m * 2 * ((a && b) || ((a ^^ b) && c)).toNat =
      m * a.toNat + m * b.toNat + m * c.toNat := by
  cases a <;> cases b <;> cases c <;> simp <;> omega

/-- The final carry accounts exactly for all truncated weight. -/
theorem val_addC_carry (ρ : Nat → Bool) {w h : Nat} (hw : w ≤ 2 ^ h) (x y : Word) (c : Expr) :
    val ρ w (addC h x y c) + 2 ^ w * ((carry h w x y c).eval ρ).toNat =
      val ρ w x + val ρ w y + (c.eval ρ).toNat := by
  rw [eval_carry_ripple ρ hw]
  induction w with
  | zero => simp [val, CarryMap.ripple]
  | succ w ih =>
    have hw' : w ≤ 2 ^ h := Nat.le_of_succ_le hw
    specialize ih hw'
    have hb := weighted_bit (2 ^ w) ((x w).eval ρ) ((y w).eval ρ)
      (CarryMap.ripple ρ x y (c.eval ρ) w)
    rw [val, val, val, Nat.pow_succ, CarryMap.ripple]
    rw [show addC h x y c w = .xor (.xor (x w) (y w)) (carry h w x y c) from rfl,
      Expr.eval, Expr.eval, eval_carry_ripple ρ hw']
    omega

theorem eval_carry (ρ : Nat → Bool) {w h : Nat} (hw : w ≤ 2 ^ h) (x y : Word) (c : Expr) :
    (carry h w x y c).eval ρ =
      decide (2 ^ w ≤ val ρ w x + val ρ w y + (c.eval ρ).toNat) := by
  have he := val_addC_carry ρ hw x y c
  have hl := val_lt ρ w (addC h x y c)
  cases hb : (carry h w x y c).eval ρ <;> simp [hb] at he ⊢ <;> omega

theorem val_addC (ρ : Nat → Bool) {w h : Nat} (hw : w ≤ 2 ^ h) (x y : Word) (c : Expr) :
    val ρ w (addC h x y c) = (val ρ w x + val ρ w y + (c.eval ρ).toNat) % 2 ^ w := by
  rw [← val_addC_carry ρ hw x y c]
  cases (carry h w x y c).eval ρ <;> simp [Nat.mod_eq_of_lt (val_lt ρ w (addC h x y c))]

theorem val_add (ρ : Nat → Bool) {w h : Nat} (hw : w ≤ 2 ^ h) (x y : Word) :
    val ρ w (add h x y) = (val ρ w x + val ρ w y) % 2 ^ w := by
  simp [add, val_addC ρ hw, Expr.eval]

theorem val_add_of_lt (ρ : Nat → Bool) {w h : Nat} (hw : w ≤ 2 ^ h) {x y : Word}
    (hxy : val ρ w x + val ρ w y < 2 ^ w) :
    val ρ w (add h x y) = val ρ w x + val ρ w y := by
  rw [val_add ρ hw, Nat.mod_eq_of_lt hxy]

def invWord (x : Word) : Word := fun i => .not (x i)

theorem val_invWord (ρ : Nat → Bool) (w : Nat) (x : Word) :
    val ρ w x + val ρ w (invWord x) + 1 = 2 ^ w := by
  induction w with
  | zero => simp [val]
  | succ w ih =>
    rw [val, val, Nat.pow_succ]
    rw [show invWord x w = .not (x w) from rfl, Expr.eval]
    cases (x w).eval ρ <;> simp <;> omega

theorem shallow_invWord {w d : Nat} {x : Word} (hx : Shallow w x d) :
    Shallow w (invWord x) (d + 1) := fun i hi => Nat.succ_le_succ (hx i hi)

def sub (h : Nat) (x y : Word) : Word := addC h x (invWord y) (.lit true)

/-- The high carry of `y - x` signals that there was no borrow. -/
def ule (h w : Nat) (x y : Word) : Expr := carry h w y (invWord x) (.lit true)

def ult (h w : Nat) (x y : Word) : Expr := .not (ule h w y x)

theorem eval_ule (ρ : Nat → Bool) {w h : Nat} (hw : w ≤ 2 ^ h) (x y : Word) :
    (ule h w x y).eval ρ = decide (val ρ w x ≤ val ρ w y) := by
  have hi := val_invWord ρ w x
  have he : 2 ^ w ≤ val ρ w y + val ρ w (invWord x) + 1 ↔ val ρ w x ≤ val ρ w y := by
    omega
  simp [ule, eval_carry ρ hw, Expr.eval, he]

theorem eval_ult (ρ : Nat → Bool) {w h : Nat} (hw : w ≤ 2 ^ h) (x y : Word) :
    (ult h w x y).eval ρ = decide (val ρ w x < val ρ w y) := by
  by_cases hxy : val ρ w x < val ρ w y
  · simp [ult, Expr.eval, eval_ule ρ hw, hxy, Nat.not_le.mpr hxy]
  · simp [ult, Expr.eval, eval_ule ρ hw, hxy, Nat.le_of_not_gt hxy]

theorem val_sub (ρ : Nat → Bool) {w h : Nat} (hw : w ≤ 2 ^ h) (x y : Word) :
    val ρ w (sub h x y) = (val ρ w x + 2 ^ w - val ρ w y) % 2 ^ w := by
  have hi := val_invWord ρ w y
  have he : val ρ w x + val ρ w (invWord y) + 1 = val ρ w x + 2 ^ w - val ρ w y := by
    omega
  simp [sub, val_addC ρ hw, Expr.eval, he]

theorem val_sub_of_le (ρ : Nat → Bool) {w h : Nat} (hw : w ≤ 2 ^ h) {x y : Word}
    (hyx : val ρ w y ≤ val ρ w x) :
    val ρ w (sub h x y) = val ρ w x - val ρ w y := by
  have hx := val_lt ρ w x
  have he : val ρ w x + 2 ^ w - val ρ w y = val ρ w x - val ρ w y + 2 ^ w := by omega
  rw [val_sub ρ hw, he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem val_sub_of_lt (ρ : Nat → Bool) {w h : Nat} (hw : w ≤ 2 ^ h) {x y : Word}
    (hxy : val ρ w x < val ρ w y) :
    val ρ w (sub h x y) = val ρ w x + 2 ^ w - val ρ w y := by
  have hy := val_lt ρ w y
  rw [val_sub ρ hw, Nat.mod_eq_of_lt (by omega)]

theorem shallow_sub {w d : Nat} {x y : Word} (h : Nat)
    (hx : Shallow w x d) (hy : Shallow w y d) :
    Shallow w (sub h x y) (d + 2 * h + 5) := by
  have hx' := hx.mono (Nat.le_succ d)
  exact (shallow_addC (c := .lit true) h hx' (shallow_invWord hy) (Nat.zero_le _)).mono
    (by omega)

theorem depth_ule {w d : Nat} {x y : Word} (h : Nat)
    (hx : Shallow w x d) (hy : Shallow w y d) :
    (ule h w x y).depth ≤ d + 2 * h + 4 := by
  have hy' := hy.mono (Nat.le_succ d)
  have he := depth_carry (c := .lit true) h hy' (shallow_invWord hx) (Nat.zero_le _)
  unfold ule
  omega

theorem depth_ult {w d : Nat} {x y : Word} (h : Nat)
    (hx : Shallow w x d) (hy : Shallow w y d) :
    (ult h w x y).depth ≤ d + 2 * h + 5 :=
  Nat.succ_le_succ (depth_ule h hy hx)

/-! Signed words use two's complement, with the empty word representing zero. -/

def sval (ρ : Nat → Bool) : Nat → Word → Int
  | 0, _ => 0
  | k + 1, x => (val ρ k x : Int) - (if (x k).eval ρ then ((2 ^ k : Nat) : Int) else 0)

def signedBias : Nat → Int
  | 0 => 0
  | k + 1 => ((2 ^ k : Nat) : Int)

def FitsSigned (w : Nat) (z : Int) : Prop :=
  0 ≤ z + signedBias w ∧ z + signedBias w < ((2 ^ w : Nat) : Int)

theorem fitsSigned_succ (k : Nat) (z : Int) :
    FitsSigned (k+1) z ↔ -((2 ^ k : Nat) : Int) ≤ z ∧ z < ((2 ^ k : Nat) : Int) := by
  rw [FitsSigned, signedBias, Nat.pow_succ]
  omega

def flipSign (w : Nat) (x : Word) : Word :=
  fun i => if i + 1 = w then .not (x i) else x i

def sle (h w : Nat) (x y : Word) : Expr := ule h w (flipSign w x) (flipSign w y)

def slt (h w : Nat) (x y : Word) : Expr := ult h w (flipSign w x) (flipSign w y)

private theorem val_flipSign_low (ρ : Nat → Bool) {n w : Nat} (hn : n < w) (x : Word) :
    val ρ n (flipSign w x) = val ρ n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [val, val, ih (by omega)]
    simp [flipSign, Nat.ne_of_lt hn]

theorem val_flipSign (ρ : Nat → Bool) (w : Nat) (x : Word) :
    (val ρ w (flipSign w x) : Int) = sval ρ w x + signedBias w := by
  cases w with
  | zero => rfl
  | succ k =>
    rw [val, val_flipSign_low ρ (Nat.lt_succ_self k), sval, signedBias]
    rw [show flipSign (k+1) x k = .not (x k) by simp [flipSign], Expr.eval]
    cases (x k).eval ρ <;> simp <;> omega

theorem sval_fits (ρ : Nat → Bool) (w : Nat) (x : Word) : FitsSigned w (sval ρ w x) := by
  unfold FitsSigned
  rw [← val_flipSign]
  have hl := val_lt ρ w (flipSign w x)
  omega

theorem val_eq_sval (ρ : Nat → Bool) (w : Nat) (x : Word) :
    (val ρ w x : Int) = sval ρ w x ∨
    (val ρ w x : Int) = sval ρ w x + ((2 ^ w : Nat) : Int) := by
  cases w with
  | zero => exact Or.inl rfl
  | succ k =>
    rw [val, sval, Nat.pow_succ]
    cases (x k).eval ρ <;> simp <;> omega

/-- Under the width hypothesis the unsigned gates also implement exact signed arithmetic. -/
theorem sval_addC (ρ : Nat → Bool) {w h : Nat} (hw : w ≤ 2 ^ h) (x y : Word) (c : Expr)
    (hf : FitsSigned w (sval ρ w x + sval ρ w y + (c.eval ρ).toNat)) :
    sval ρ w (addC h x y c) = sval ρ w x + sval ρ w y + (c.eval ρ).toNat := by
  have he := val_addC_carry ρ hw x y c
  have hx := val_eq_sval ρ w x
  have hy := val_eq_sval ρ w y
  have hz := val_eq_sval ρ w (addC h x y c)
  have hb := sval_fits ρ w (addC h x y c)
  unfold FitsSigned at hf hb
  cases hc : (carry h w x y c).eval ρ <;> simp [hc] at he <;> omega

theorem sval_add (ρ : Nat → Bool) {w h : Nat} (hw : w ≤ 2 ^ h) (x y : Word)
    (hf : FitsSigned w (sval ρ w x + sval ρ w y)) :
    sval ρ w (add h x y) = sval ρ w x + sval ρ w y := by
  simpa [add, Expr.eval] using sval_addC ρ hw x y (.lit false) (by simpa [Expr.eval] using hf)

theorem sval_sub (ρ : Nat → Bool) {w h : Nat} (hw : w ≤ 2 ^ h) (x y : Word)
    (hf : FitsSigned w (sval ρ w x - sval ρ w y)) :
    sval ρ w (sub h x y) = sval ρ w x - sval ρ w y := by
  have hx := val_eq_sval ρ w x
  have hy := val_eq_sval ρ w y
  have hz := val_eq_sval ρ w (sub h x y)
  have hb := sval_fits ρ w (sub h x y)
  unfold FitsSigned at hf hb
  by_cases hyx : val ρ w y ≤ val ρ w x
  · have he := val_sub_of_le ρ hw hyx
    omega
  · have hly := val_lt ρ w y
    have he := val_sub_of_lt ρ hw (Nat.lt_of_not_ge hyx)
    omega

theorem eval_sle (ρ : Nat → Bool) {w h : Nat} (hw : w ≤ 2 ^ h) (x y : Word) :
    (sle h w x y).eval ρ = decide (sval ρ w x ≤ sval ρ w y) := by
  have hx := val_flipSign ρ w x
  have hy := val_flipSign ρ w y
  have he : val ρ w (flipSign w x) ≤ val ρ w (flipSign w y) ↔ sval ρ w x ≤ sval ρ w y := by
    omega
  simp [sle, eval_ule ρ hw, he]

theorem eval_slt (ρ : Nat → Bool) {w h : Nat} (hw : w ≤ 2 ^ h) (x y : Word) :
    (slt h w x y).eval ρ = decide (sval ρ w x < sval ρ w y) := by
  have hx := val_flipSign ρ w x
  have hy := val_flipSign ρ w y
  have he : val ρ w (flipSign w x) < val ρ w (flipSign w y) ↔ sval ρ w x < sval ρ w y := by
    omega
  simp [slt, eval_ult ρ hw, he]

theorem shallow_flipSign {w d : Nat} {x : Word} (hx : Shallow w x d) :
    Shallow w (flipSign w x) (d + 1) := by
  intro i hi
  unfold flipSign
  split
  · exact Nat.succ_le_succ (hx i hi)
  · exact Nat.le_succ_of_le (hx i hi)

theorem depth_sle {w d : Nat} {x y : Word} (h : Nat)
    (hx : Shallow w x d) (hy : Shallow w y d) :
    (sle h w x y).depth ≤ d + 2 * h + 5 := by
  exact Nat.le_trans (depth_ule h (shallow_flipSign hx) (shallow_flipSign hy)) (by omega)

theorem depth_slt {w d : Nat} {x y : Word} (h : Nat)
    (hx : Shallow w x d) (hy : Shallow w y d) :
    (slt h w x y).depth ≤ d + 2 * h + 6 := by
  exact Nat.le_trans (depth_ult h (shallow_flipSign hx) (shallow_flipSign hy)) (by omega)

#print axioms CarryMap.run_tree
#print axioms CarryMap.depth_tree
#print axioms depth_carry
#print axioms val_addC_carry
#print axioms eval_carry
#print axioms val_addC
#print axioms val_add
#print axioms shallow_addC
#print axioms shallow_add
#print axioms eval_ule
#print axioms eval_ult
#print axioms val_sub
#print axioms shallow_sub
#print axioms depth_ule
#print axioms depth_ult
#print axioms sval_addC
#print axioms sval_add
#print axioms sval_sub
#print axioms eval_sle
#print axioms eval_slt
#print axioms depth_sle
#print axioms depth_slt

end CCV.Words
