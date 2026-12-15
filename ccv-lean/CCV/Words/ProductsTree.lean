import CCV.Words.Wiring

namespace CCV.Words

/-- Arithmetic is specified at the observed width; no requirements on higher bits. -/
def AddsAt (plus : Word → Word → Word) (u : Nat) : Prop :=
  ∀ ρ x y, val ρ u (plus x y) = (val ρ u x + val ρ u y) % 2 ^ u

def AddDepthAt (plus : Word → Word → Word) (u k : Nat) : Prop :=
  ∀ {d x y}, Shallow u x d → Shallow u y d → Shallow u (plus x y) (d + k)

/-- Left-to-right arithmetic semantics, independent of the expression tree. -/
def natSteps (op : Nat → Nat → Nat) (e : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => e
  | n + 1, f => op (natSteps op e n f) (f n)

def natSum (n : Nat) (f : Nat → Nat) : Nat := natSteps Nat.add 0 n f

theorem natSum_zero (f : Nat → Nat) : natSum 0 f = 0 := rfl

theorem natSum_succ (n : Nat) (f : Nat → Nat) :
    natSum (n + 1) f = natSum n f + f n := rfl

private theorem natSteps_split {op : Nat → Nat → Nat} {e : Nat}
    (hr : ∀ a, op a e = a) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (a b : Nat) (f : Nat → Nat) :
    natSteps op e (a + b) f = op (natSteps op e a f) (natSteps op e b (fun i => f (a + i))) := by
  induction b with
  | zero => rw [Nat.add_zero, natSteps, hr]
  | succ b ih => rw [Nat.add_succ, natSteps, ih, natSteps, hassoc]

/-- A complete tree of height `t`, using neutral leaves past the requested length. -/
def wordTree (join : Word → Word → Word) (empty : Word) : Nat → Nat → (Nat → Word) → Word
  | 0, n, f => if n = 0 then empty else f 0
  | t + 1, n, f =>
    let l := min n (2 ^ t)
    join (wordTree join empty t l f) (wordTree join empty t (n - l) (fun i => f (l + i)))

variable {u w t n d k : Nat} {plus : Word → Word → Word} {f : Nat → Word}

theorem val_wordTree (ρ : Nat → Bool) {op : Nat → Nat → Nat} {e : Nat}
    {join : Word → Word → Word} {empty : Word}
    (hl : ∀ a, op e a = a) (hr : ∀ a, op a e = a)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hmod : ∀ a b, op (a % 2 ^ u) (b % 2 ^ u) % 2 ^ u = op a b % 2 ^ u)
    (he : val ρ u empty = e % 2 ^ u)
    (hj : ∀ x y, val ρ u (join x y) = op (val ρ u x) (val ρ u y) % 2 ^ u)
    (hn : n ≤ 2 ^ t) (f : Nat → Word) :
    val ρ u (wordTree join empty t n f) =
      natSteps op e n (fun i => val ρ u (f i)) % 2 ^ u := by
  induction t generalizing n f with
  | zero =>
    rw [Nat.pow_zero] at hn
    rcases show n = 0 ∨ n = 1 by omega with h | h
    · subst n; exact he
    · subst n
      rw [wordTree, ite_eq_right (by decide : ¬1 = 0), natSteps, natSteps, hl,
        Nat.mod_eq_of_lt (val_lt ρ u (f 0))]
  | succ t ih =>
    rw [Nat.pow_succ] at hn
    let l := min n (2 ^ t)
    have hleft : l ≤ 2 ^ t := Nat.min_le_right _ _
    have hright : n - l ≤ 2 ^ t := by unfold l; omega
    have hs := natSteps_split hr hassoc l (n - l) (fun i => val ρ u (f i))
    rw [Nat.add_sub_of_le (show l ≤ n from Nat.min_le_left _ _)] at hs
    rw [wordTree, hj, ih hleft, ih hright, hmod, hs]

theorem shallow_wordTree {join : Word → Word → Word} {empty : Word}
    (he : Shallow u empty d)
    (hj : ∀ {a x y}, Shallow u x a → Shallow u y a → Shallow u (join x y) (a + k))
    (hf : ∀ i, i < n → Shallow u (f i) d) :
    Shallow u (wordTree join empty t n f) (d + t * k) := by
  induction t generalizing n f with
  | zero =>
    rw [wordTree, Nat.zero_mul, Nat.add_zero]
    split
    · exact he
    · exact hf 0 (by omega)
  | succ t ih =>
    rw [wordTree, Nat.succ_mul, ← Nat.add_assoc]
    apply hj
    · exact ih (fun i hi => hf i (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)))
    · exact ih (fun i hi => hf _ (by omega))

def sumTree (plus : Word → Word → Word) (t n : Nat) (f : Nat → Word) : Word :=
  wordTree plus (fun _ => .lit false) t n f

private theorem val_zeroBits (ρ : Nat → Bool) (u : Nat) :
    val ρ u (fun _ => .lit false) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => simp [val, ih, Expr.eval]

theorem val_sumTree (ρ : Nat → Bool) (ha : AddsAt plus u) (hn : n ≤ 2 ^ t) (f : Nat → Word) :
    val ρ u (sumTree plus t n f) = natSum n (fun i => val ρ u (f i)) % 2 ^ u := by
  unfold sumTree natSum
  apply val_wordTree ρ Nat.zero_add Nat.add_zero Nat.add_assoc _ _ (ha ρ) hn
  · exact fun a b => (Nat.add_mod a b (2 ^ u)).symm
  · rw [val_zeroBits, Nat.zero_mod]

theorem shallow_sumTree (ha : AddDepthAt plus u k) (hf : ∀ i, i < n → Shallow u (f i) d) :
    Shallow u (sumTree plus t n f) (d + t * k) :=
  shallow_wordTree (fun _ _ => Nat.zero_le d) ha hf

theorem natSum_le_mul {g : Nat → Nat} {b : Nat} (hg : ∀ i, i < n → g i ≤ b) :
    natSum n g ≤ n * b := by
  induction n with
  | zero => simp [natSum_zero]
  | succ n ih =>
    rw [natSum_succ, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => hg i (Nat.lt_succ_of_lt hi))) (hg n (Nat.lt_succ_self n))

theorem natSum_lt_pow {g : Nat → Nat} (hn : n ≤ 2 ^ t) (hg : ∀ i, i < n → g i < 2 ^ w) :
    natSum n g < 2 ^ (w + t) := by
  have hp := Nat.two_pow_pos w
  rw [Nat.add_comm w t, Nat.pow_add]
  calc
    natSum n g ≤ n * (2 ^ w - 1) := natSum_le_mul (fun i hi => by have := hg i hi; omega)
    _ ≤ 2 ^ t * (2 ^ w - 1) := Nat.mul_le_mul_right _ hn
    _ < 2 ^ t * 2 ^ w := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos t)

/-- Forget all input bits beyond `w` before summing at width `w + t`. -/
def sumWide (plus : Word → Word → Word) (t w n : Nat) (f : Nat → Word) : Word :=
  sumTree plus t n (fun i => Wire.low w (f i))

theorem val_sumWide (ρ : Nat → Bool) (ha : AddsAt plus (w + t)) (hn : n ≤ 2 ^ t)
    (f : Nat → Word) : val ρ (w + t) (sumWide plus t w n f) = natSum n (fun i => val ρ w (f i)) := by
  rw [sumWide, val_sumTree ρ ha hn]
  simp only [Wire.low_val, Nat.min_eq_left (Nat.le_add_right w t)]
  exact Nat.mod_eq_of_lt (natSum_lt_pow hn (fun i _ => val_lt ρ w (f i)))

theorem shallow_sumWide (ha : AddDepthAt plus (w + t) k) (hf : ∀ i, i < n → Shallow w (f i) d) :
    Shallow (w + t) (sumWide plus t w n f) (d + t * k) :=
  shallow_sumTree ha (fun i hi => Wire.low_depth _ (hf i hi))

#print axioms val_sumTree
#print axioms shallow_sumTree
#print axioms val_sumWide
#print axioms shallow_sumWide

end CCV.Words
