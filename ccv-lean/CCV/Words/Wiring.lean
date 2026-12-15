import CCV.Words.Base

namespace CCV.Words.Wire

variable {w d n k : Nat} {x y : Word}

/-- Zero-extension, or truncation if fewer bits are observed. -/
def low (n : Nat) (x : Word) : Word := fun i => if i < n then x i else .lit false

theorem low_val (ρ : Nat → Bool) (x : Word) (n w : Nat) :
    val ρ w (low n x) = val ρ (min n w) x := by
  induction w with
  | zero => simp [val]
  | succ w ih =>
    rw [val, ih]
    by_cases h : w < n
    · rw [Nat.min_eq_right (Nat.le_of_lt h), Nat.min_eq_right h, val]
      simp [low, h]
    · rw [Nat.min_eq_left (Nat.le_of_not_gt h), Nat.min_eq_left (by omega)]
      simp [low, h, Expr.eval]

theorem low_depth (w : Nat) (hx : Shallow n x d) : Shallow w (low n x) d := by
  intro i _
  unfold low
  split
  · exact hx _ ‹_›
  · exact Nat.zero_le _

theorem split_val (ρ : Nat → Bool) (x : Word) (k w : Nat) :
    val ρ (k + w) x = val ρ k x + 2 ^ k * val ρ w (fun i => x (k + i)) := by
  induction w with
  | zero => simp [val]
  | succ w ih =>
    rw [Nat.add_succ, val, ih, val, Nat.pow_add, Nat.mul_add,
      Nat.mul_assoc, Nat.add_assoc]

theorem narrow (ρ : Nat → Bool) (x : Word) (hn : w ≤ n) :
    val ρ w x = val ρ n x % 2 ^ w := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [split_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (val_lt ρ w x)]

/-- A fixed shift reads only the first `w` wires even for `k ≥ w`. -/
def drop (w k : Nat) (x : Word) : Word := fun i => low w x (k + i)

theorem drop_val (ρ : Nat → Bool) (x : Word) (w k : Nat) :
    val ρ w (drop w k x) = val ρ w x / 2 ^ k := by
  have e := split_val ρ (low w x) k w
  rw [low_val, Nat.min_eq_left (by omega)] at e
  rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt (val_lt ρ k (low w x)), Nat.zero_add]
  rfl

theorem drop_depth (k : Nat) (hx : Shallow w x d) : Shallow w (drop w k x) d := by
  intro i _
  exact low_depth (k+i+1) hx (k+i) (Nat.lt_succ_self _)

def unitAt (j : Nat) : Word := fun i => .lit (decide (i = j))

theorem unit_val (ρ : Nat → Bool) (j w : Nat) :
    val ρ w (unitAt j) = if j < w then 2 ^ j else 0 := by
  induction w with
  | zero => simp [val]
  | succ w ih =>
    rw [val, ih]
    by_cases h : w = j
    · subst w; simp [unitAt, Expr.eval]
    · by_cases hj : j < w
      · simp [unitAt, Expr.eval, h, hj, show j < w + 1 by omega]
      · simp [unitAt, Expr.eval, h, hj, show ¬j < w + 1 by omega]

theorem unit_depth (j : Nat) : Shallow w (unitAt j) d := fun _ _ => Nat.zero_le _

def choose (c : Expr) (x y : Word) : Word := fun i =>
  .or (.and c (x i)) (.and (.not c) (y i))

theorem choose_val (ρ : Nat → Bool) (c : Expr) (x y : Word) (w : Nat) :
    val ρ w (choose c x y) = if c.eval ρ then val ρ w x else val ρ w y := by
  induction w with
  | zero => simp [val]
  | succ w ih =>
    rw [val, ih]
    cases h : c.eval ρ <;> simp [choose, Expr.eval, h, val]

theorem choose_depth {c : Expr} (hc : c.depth ≤ d)
    (hx : Shallow w x d) (hy : Shallow w y d) : Shallow w (choose c x y) (d + 3) := by
  intro i hi
  have := hx i hi
  have := hy i hi
  simp only [choose, Expr.depth]
  omega

/-- Both subtrees are constructed irrespective of the value of `test`. -/
def pick (test : Nat → Expr) (f : Nat → Word) : Nat → Nat → Word
  | 0, lo => f lo
  | h+1, lo => choose (test (lo + 2^h)) (pick test f h (lo + 2^h)) (pick test f h lo)

theorem pick_val (ρ : Nat → Bool) (test : Nat → Expr) (f : Nat → Word) (w h lo : Nat)
    (hl : (test lo).eval ρ = true) (hr : (test (lo + 2^h)).eval ρ = false) :
    ∃ j, lo ≤ j ∧ j < lo + 2^h ∧ (test j).eval ρ = true ∧
      (test (j+1)).eval ρ = false ∧ val ρ w (pick test f h lo) = val ρ w (f j) := by
  induction h generalizing lo with
  | zero => exact ⟨lo, Nat.le_refl _, Nat.lt_succ_self _, hl, hr, rfl⟩
  | succ h ih =>
    rw [pick, choose_val, Nat.pow_succ]
    rw [Nat.pow_succ] at hr
    cases hm : (test (lo + 2^h)).eval ρ with
    | false =>
      obtain ⟨j, h1, h2, h3, h4, he⟩ := ih lo hl hm
      exact ⟨j, h1, by omega, h3, h4, he⟩
    | true =>
      rw [show lo + 2^h * 2 = lo + 2^h + 2^h by omega] at hr
      obtain ⟨j, h1, h2, h3, h4, he⟩ := ih (lo+2^h) hm hr
      exact ⟨j, by omega, by omega, h3, h4, he⟩

theorem pick_depth {test : Nat → Expr} {f : Nat → Word}
    (ht : ∀ i, (test i).depth ≤ d) (hf : ∀ i, Shallow w (f i) d) (h lo : Nat) :
    Shallow w (pick test f h lo) (d + h*3) := by
  induction h generalizing lo with
  | zero => exact hf lo
  | succ h ih =>
    rw [pick, Nat.succ_mul, ← Nat.add_assoc]
    exact choose_depth (Nat.le_trans (ht _) (Nat.le_add_right _ _)) (ih _) (ih _)

#print axioms drop_val
#print axioms pick_val
#print axioms pick_depth

end CCV.Words.Wire
