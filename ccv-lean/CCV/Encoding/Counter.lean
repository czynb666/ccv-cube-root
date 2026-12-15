import CCV.Words.Carry

namespace CCV.Encoding.Counter

open Words

abbrev Pair := Word × Word

def total (ρ : Nat → Bool) (w : Nat) (v : Pair) : Nat :=
  val ρ w v.1 + val ρ w v.2

def Level (w d : Nat) (v : Pair) : Prop := Shallow w v.1 d ∧ Shallow w v.2 d

/-- A column compressor. The carry enters the next column, not the next gate. -/
def save (a b c : Word) : Pair :=
  (fun i => .xor (.xor (a i) (b i)) (c i), fun
    | 0 => .lit false
    | i+1 => .or (.and (a i) (b i)) (.and (.xor (a i) (b i)) (c i)))

def merge (x y : Pair) : Pair :=
  let v := save x.1 x.2 y.1
  save v.1 v.2 y.2

variable {w d n h : Nat} {a b c : Word} {x y : Pair} {f : Nat → Expr}

theorem save_total_carry (ρ : Nat → Bool) (w : Nat) (a b c : Word) :
    total ρ w (save a b c) + 2 ^ w * (((save a b c).2 w).eval ρ).toNat =
    val ρ w a + val ρ w b + val ρ w c := by
  unfold total
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [val, val, val, val, val, Nat.pow_succ]
    have hb : 2 ^ w * (((save a b c).1 w).eval ρ).toNat +
        2 ^ w * 2 * (((save a b c).2 (w+1)).eval ρ).toNat =
        2 ^ w * ((a w).eval ρ).toNat + 2 ^ w * ((b w).eval ρ).toNat +
          2 ^ w * ((c w).eval ρ).toNat := by
      simp only [save, Expr.eval]
      cases (a w).eval ρ <;> cases (b w).eval ρ <;> cases (c w).eval ρ <;> simp <;> omega
    omega

theorem save_total (ρ : Nat → Bool)
    (hb : val ρ w a + val ρ w b + val ρ w c < 2 ^ w) :
    total ρ w (save a b c) = val ρ w a + val ρ w b + val ρ w c := by
  have h := save_total_carry ρ w a b c
  cases he : ((save a b c).2 w).eval ρ <;> simp [he] at h <;> omega

theorem merge_total (ρ : Nat → Bool) (hb : total ρ w x + total ρ w y < 2 ^ w) :
    total ρ w (merge x y) = total ρ w x + total ρ w y := by
  unfold total at hb
  have h₁ := save_total (a := x.1) (b := x.2) (c := y.1) ρ (w := w) (by omega)
  unfold total at h₁
  unfold merge
  rw [save_total ρ (by omega), h₁]
  simp [total, Nat.add_assoc]

theorem save_level (ha : Shallow w a d) (hb : Shallow w b d) (hc : Shallow w c d) :
    Level w (d + 3) (save a b c) := by
  constructor
  · intro i hi
    have := ha i hi
    have := hb i hi
    have := hc i hi
    simp only [save, Expr.depth]
    omega
  · rintro (_ | i) hi
    · exact Nat.zero_le _
    · have := ha i (by omega)
      have := hb i (by omega)
      have := hc i (by omega)
      simp only [save, Expr.depth]
      omega

theorem merge_level (hx : Level w d x) (hy : Level w d y) :
    Level w (d + 6) (merge x y) := by
  have hz := save_level hx.1 hx.2 hy.1
  exact save_level hz.1 hz.2 (hy.2.mono (Nat.le_add_right d 3))

def leaf (e : Expr) : Pair :=
  (fun | 0 => e | _+1 => .lit false, fun _ => .lit false)

theorem leaf_total (ρ : Nat → Bool) (w : Nat) (e : Expr) :
    total ρ (w+1) (leaf e) = (e.eval ρ).toNat := by
  induction w with
  | zero => simp [total, leaf, val, Expr.eval]
  | succ w ih =>
    unfold total at *
    have he (v : Word) : val ρ (w+1+1) v =
        val ρ (w+1) v + 2 ^ (w+1) * ((v (w+1)).eval ρ).toNat := rfl
    rw [he, he]
    simpa [leaf, Expr.eval] using ih

theorem leaf_level {e : Expr} (he : e.depth ≤ d) : Level w d (leaf e) := by
  constructor
  · rintro (_ | i) _
    · exact he
    · exact Nat.zero_le _
  · exact fun _ _ => Nat.zero_le _

/-- A sum in the specification only. -/
def ones (ρ : Nat → Bool) : Nat → (Nat → Expr) → Nat
  | 0, _ => 0
  | n+1, f => ones ρ n f + ((f n).eval ρ).toNat

theorem ones_add (ρ : Nat → Bool) (i j : Nat) (f : Nat → Expr) :
    ones ρ (i+j) f = ones ρ i f + ones ρ j (fun k => f (i+k)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, ones, ih, ones, Nat.add_assoc]

theorem ones_le (ρ : Nat → Bool) (n : Nat) (f : Nat → Expr) : ones ρ n f ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [ones]; cases (f n).eval ρ <;> simp <;> omega

def tree : Nat → Nat → (Nat → Expr) → Pair
  | 0, n, f => leaf (if n = 0 then .lit false else f 0)
  | h+1, n, f =>
    let l := min n (2 ^ h)
    merge (tree h l f) (tree h (n - l) (fun i => f (l+i)))

theorem tree_total (ρ : Nat → Bool) (hn : n ≤ 2 ^ h) (hw : n < 2 ^ (w+1)) (f : Nat → Expr) :
    total ρ (w+1) (tree h n f) = ones ρ n f := by
  induction h generalizing n f with
  | zero =>
    rw [Nat.pow_zero] at hn
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;>
      simp [tree, leaf_total, ones, Expr.eval]
  | succ h ih =>
    rw [Nat.pow_succ] at hn
    let l := min n (2 ^ h)
    have hl : l ≤ n := Nat.min_le_left _ _
    have h₁ := ih (n := l) (Nat.min_le_right _ _) (by omega) f
    have h₂ := ih (n := n-l) (by unfold l; omega) (by omega) (fun i => f (l+i))
    have hs := ones_add ρ l (n-l) f
    rw [Nat.add_sub_of_le hl] at hs
    rw [tree, merge_total ρ, h₁, h₂, ← hs]
    rw [h₁, h₂, ← hs]
    exact Nat.lt_of_le_of_lt (ones_le _ _ _) hw

theorem tree_level (h : Nat) (hf : ∀ i, i < n → (f i).depth ≤ d) :
    Level w (d + h*6) (tree h n f) := by
  induction h generalizing n f with
  | zero =>
    rw [tree, Nat.zero_mul, Nat.add_zero]
    apply leaf_level
    split
    · exact Nat.zero_le _
    · exact hf 0 (by omega)
  | succ h ih =>
    rw [tree, Nat.succ_mul, ← Nat.add_assoc]
    apply merge_level
    · exact ih (fun i hi => hf i (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)))
    · exact ih (fun i hi => hf _ (by omega))

def sumBits (h n : Nat) (f : Nat → Expr) : Word :=
  add h (tree h n f).1 (tree h n f).2

theorem val_sumBits (ρ : Nat → Bool) (hn : n ≤ 2 ^ h) (f : Nat → Expr) :
    val ρ (h+1) (sumBits h n f) = ones ρ n f := by
  have hw : n < 2 ^ (h+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos h; omega
  have hh : h+1 ≤ 2 ^ h := Nat.lt_two_pow_self
  have hs := tree_total ρ hn hw f
  unfold total at hs
  rw [sumBits, val_add_of_lt ρ hh (by rw [hs]; exact Nat.lt_of_le_of_lt (ones_le _ _ _) hw), hs]

theorem depth_sumBits (h : Nat) (hf : ∀ i, i < n → (f i).depth ≤ d) :
    Shallow (h+1) (sumBits h n f) (d + h*8 + 4) := by
  have ht := tree_level (w := h+1) h hf
  exact (shallow_add (show h+1 ≤ 2 ^ h from Nat.lt_two_pow_self) ht.1 ht.2).mono (by omega)

/-- Truncating the supplied comparison limit at `n` avoids any high-bit promise. -/
def fits (h n s : Nat) (f : Nat → Expr) : Expr :=
  ule h (h+1) (sumBits h n f) (sumBits h n (fun i => .lit (decide (i < s))))

theorem eval_fits (ρ : Nat → Bool) (hn : n ≤ 2 ^ h) (s : Nat) (f : Nat → Expr) :
    (fits h n s f).eval ρ = true ↔ ones ρ n f ≤ s := by
  have hcap (m : Nat) : ones ρ m (fun i => .lit (decide (i < s))) = min m s := by
    induction m with
    | zero => simp [ones]
    | succ m ih =>
      rw [ones, ih, Expr.eval]
      by_cases hms : m < s <;> simp [hms] <;> omega
  have hh : h+1 ≤ 2 ^ h := Nat.lt_two_pow_self
  rw [fits, eval_ule ρ hh, val_sumBits ρ hn, val_sumBits ρ hn, hcap, decide_eq_true_eq]
  have := ones_le ρ n f
  omega

theorem depth_fits (h s : Nat) (hf : ∀ i, i < n → (f i).depth ≤ d) :
    (fits h n s f).depth ≤ d + h*10 + 8 := by
  have hc : ∀ i, i < n → (Expr.lit (decide (i < s))).depth ≤ d := fun _ _ => Nat.zero_le _
  exact Nat.le_trans (depth_ule h (depth_sumBits h hf) (depth_sumBits h hc)) (by omega)

#print axioms val_sumBits
#print axioms eval_fits
#print axioms depth_fits

end CCV.Encoding.Counter
