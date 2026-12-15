import Init

namespace CCV.Words

/-- Fan-in at most two. Input variables are addressed independently of their values. -/
inductive Expr where
  | lit (b : Bool)
  | var (i : Nat)
  | and (a b : Expr)
  | or (a b : Expr)
  | xor (a b : Expr)
  | not (a : Expr)

def Expr.eval (ρ : Nat → Bool) : Expr → Bool
  | .lit b => b
  | .var i => ρ i
  | .and a b => a.eval ρ && b.eval ρ
  | .or a b => a.eval ρ || b.eval ρ
  | .xor a b => a.eval ρ ^^ b.eval ρ
  | .not a => !(a.eval ρ)

def Expr.depth : Expr → Nat
  | .lit _ | .var _ => 0
  | .and a b | .or a b | .xor a b => max a.depth b.depth + 1
  | .not a => a.depth + 1

abbrev Word := Nat → Expr

/-- Only the first `w` positions of a word are observed, low bit first. -/
def val (ρ : Nat → Bool) : Nat → Word → Nat
  | 0, _ => 0
  | w + 1, x => val ρ w x + 2 ^ w * ((x w).eval ρ).toNat

def Shallow (w : Nat) (x : Word) (d : Nat) : Prop :=
  ∀ i, i < w → (x i).depth ≤ d

theorem val_lt (ρ : Nat → Bool) (w : Nat) (x : Word) : val ρ w x < 2 ^ w := by
  induction w with
  | zero => simp [val]
  | succ w ih =>
    rw [val, Nat.pow_succ]
    cases (x w).eval ρ <;> simp <;> omega

theorem Shallow.mono {w d e : Nat} {x : Word} (h : Shallow w x d) (le : d ≤ e) :
    Shallow w x e := fun i hi => Nat.le_trans (h i hi) le

end CCV.Words
