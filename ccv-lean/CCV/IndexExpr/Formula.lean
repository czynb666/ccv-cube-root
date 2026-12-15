import CCV.IndexExpr.Subst
import CCV.IndexExpr.RowsShape

namespace CCV.IndexExpr
open Registers

/-- A convenient way to compose many independently specified size formulas.
    Only `term`, never `val`, is an input to the compiler. -/
structure Form (v : Nat) where
  term : Expr v
  val : Nat → Bank v → Nat
  spec : ∀ z s, term.eval z s = val z s

namespace Form
variable {v : Nat}

def ofExpr (e : Expr v) : Form v := ⟨e, fun z s => e.eval z s, fun _ _ => rfl⟩

def named (f : Nat → Bank v → Nat) (x : Form v)
    (h : ∀ z s, x.val z s = f z s := by intros; rfl) : Form v :=
  ⟨x.term, f, fun z s => (x.spec z s).trans (h z s)⟩

def const (k : Nat) : Form v := ⟨.lit k, fun _ _ => k, fun _ _ => rfl⟩
instance (k : Nat) : OfNat (Form v) k := ⟨const k⟩

def binary (op : Bin) (x y : Form v) : Form v :=
  ⟨.bin op x.term y.term, fun z s => op.eval (x.val z s) (y.val z s), by
    intro z s
    rw [Expr.eval, x.spec, y.spec]⟩

instance : Add (Form v) := ⟨binary .add⟩
instance : Mul (Form v) := ⟨binary .mul⟩
instance : Sub (Form v) := ⟨binary .sub⟩

def log (x : Form v) : Form v :=
  ⟨.log x.term, fun z s => (x.val z s).log2, by intro z s; rw [Expr.eval, x.spec]⟩

def least (x y : Form v) : Form v :=
  ⟨.iteLt x.term y.term x.term y.term, fun z s => min (x.val z s) (y.val z s), by
    intro z s
    rw [Expr.eval, x.spec, y.spec]
    split <;> omega⟩

def greatest (x y : Form v) : Form v :=
  ⟨.iteLt x.term y.term y.term x.term, fun z s => max (x.val z s) (y.val z s), by
    intro z s
    rw [Expr.eval, x.spec, y.spec]
    split <;> omega⟩

def wk (x : Form v) : Form (v+1) :=
  ⟨x.term.wk, fun z s => x.val z (fun i => s i.succ), by
    intro z s
    rw [Expr.eval_wk, x.spec]⟩

def index : Form (v+1) := ⟨.var 0, fun _ s => s 0, fun _ _ => rfl⟩

def sum (x : Form v) (body : Form (v+1)) : Form v :=
  ⟨.sum x.term body.term, fun z s => total (fun i => body.val z (push i s)) (x.val z s), by
    intro z s
    simp only [Expr.eval, x.spec, body.spec]⟩

def rounds (x : Form v) : Form v :=
  ⟨Rows.rounds x.term, fun z s => Series.rounds (x.val z s), by
    intro z s
    rw [Rows.eval_rounds, x.spec]⟩

end Form

/-- A height carries the expression for its power of two. This avoids a
    general exponentiation constructor, which would break polynomial closure. -/
structure Level (v : Nat) where
  h : Form v
  pow : Expr v
  spec : ∀ z s, pow.eval z s = 2 ^ h.val z s

namespace Level
variable {v : Nat}

def span (x : Level v) : Form v := ⟨x.pow, fun z s => 2 ^ x.h.val z s, x.spec⟩

def fixed (k : Nat) : Level v := ⟨.const k, .lit (2^k), fun _ _ => rfl⟩

def bits (x : Form v) : Level v :=
  ⟨x.log + 1, x.term.top * 2, by
    intro z s
    change 2 ^ (x.term.eval z s).log2 * 2 = 2 ^ ((x.val z s).log2 + 1)
    rw [x.spec, Nat.pow_succ]⟩

def ceil (x : Form v) : Level v :=
  ⟨x.rounds, .iteLt x.term 2 1 ((x.term - 1).top * 2), by
    intro z s
    change (if x.term.eval z s < 1+1 then 1 else 2 ^ (x.term.eval z s - 1).log2 * 2) =
      2 ^ Series.rounds (x.val z s)
    simp only [x.spec, Nat.lt_succ_iff, Series.rounds]
    split
    · rfl
    · exact (Nat.pow_succ ..).symm⟩

def plus (x y : Level v) : Level v :=
  ⟨x.h + y.h, x.pow * y.pow, by
    intro z s
    change x.pow.eval z s * y.pow.eval z s = 2 ^ (x.h.val z s + y.h.val z s)
    rw [x.spec, y.spec, Nat.pow_add]⟩

def twice (x : Level v) : Level v :=
  ⟨2 * x.h, x.pow * x.pow, by
    intro z s
    change x.pow.eval z s * x.pow.eval z s = 2 ^ (2 * x.h.val z s)
    rw [x.spec, Nat.two_mul, Nat.pow_add]⟩

def slots (x : Level v) : Form v :=
  Form.named (fun z s => Sharing.slots (x.h.val z s)) ((x.plus (.fixed 1)).span - 1)

#print axioms ceil
#print axioms slots

end Level
end CCV.IndexExpr
