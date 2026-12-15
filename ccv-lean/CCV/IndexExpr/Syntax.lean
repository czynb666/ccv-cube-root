import CCV.Registers.Rules

namespace CCV.IndexExpr
open Registers

/-- A binder pushes its index at zero and shifts older variables by one. -/
def push {v : Nat} (i : Nat) (s : Bank v) : Bank (v+1) := Fin.cases i s

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => total f m + f m

inductive Bin where
  | add | sub | mul | div | mod

def Bin.eval : Bin → Nat → Nat → Nat
  | .add => Nat.add
  | .sub => Nat.sub
  | .mul => Nat.mul
  | .div => Nat.div
  | .mod => Nat.mod

inductive Expr : Nat → Type where
  | lit {v} (c : Nat) : Expr v
  | param {v} : Expr v
  | var {v} (i : Fin v) : Expr v
  | bin {v} (op : Bin) (a b : Expr v) : Expr v
  | log {v} (a : Expr v) : Expr v
  | top {v} (a : Expr v) : Expr v
  | iteLt {v} (a b t f : Expr v) : Expr v
  | sum {v} (a : Expr v) (body : Expr (v+1)) : Expr v

namespace Expr
variable {v : Nat}

def eval (n : Nat) {v : Nat} (s : Bank v) : Expr v → Nat
  | .lit c => c
  | .param => n
  | .var i => s i
  | .bin op a b => op.eval (a.eval n s) (b.eval n s)
  | .log a => (a.eval n s).log2
  | .top a => 2 ^ (a.eval n s).log2
  | .iteLt a b t f => if a.eval n s < b.eval n s then t.eval n s else f.eval n s
  | .sum a body => total (fun i => body.eval n (push i s)) (a.eval n s)

instance : Add (Expr v) := ⟨.bin .add⟩
instance : Sub (Expr v) := ⟨.bin .sub⟩
instance : Mul (Expr v) := ⟨.bin .mul⟩
instance : Div (Expr v) := ⟨.bin .div⟩
instance : Mod (Expr v) := ⟨.bin .mod⟩
instance (c : Nat) : OfNat (Expr v) c := ⟨.lit c⟩

def powC (x : Expr v) : Nat → Expr v
  | 0 => 1
  | k+1 => powC x k * x

theorem eval_powC (x : Expr v) (n : Nat) (s : Bank v) (k : Nat) :
    (x.powC k).eval n s = (x.eval n s)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (x.powC k).eval n s * x.eval n s = _
    rw [ih, Nat.pow_succ]

/-- Strict bound on all subexpressions, including all visits to the body.
    Both conditional branches are bounded, even though only one executes. -/
def Small (n : Nat) {v : Nat} (s : Bank v) (B : Nat) : Expr v → Prop
  | .lit c => c < B
  | .param => n < B
  | .var i => s i < B
  | .bin op a b => a.Small n s B ∧ b.Small n s B ∧ (.bin op a b : Expr v).eval n s < B
  | .log a => a.Small n s B ∧ (a.eval n s).log2 < B
  | .top a => a.Small n s B ∧ 2 ^ (a.eval n s).log2 < B
  | .iteLt a b t f => a.Small n s B ∧ b.Small n s B ∧ t.Small n s B ∧ f.Small n s B
  | .sum a body => a.Small n s B ∧ (∀ i, i < a.eval n s → body.Small n (push i s) B) ∧
      (.sum a body : Expr v).eval n s < B

end Expr
end CCV.IndexExpr
