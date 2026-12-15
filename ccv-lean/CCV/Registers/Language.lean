import CCV.Replay.Uniform

namespace CCV.Registers

open CCV.Replay

abbrev Bank (d : Nat) := Fin d → Nat

variable {d : Nat}

def put (s : Bank d) (j : Fin d) (v : Nat) : Bank d := fun i => if i = j then v else s i

def start (j : Fin d) (i : Nat) : Bank d := put (fun _ => 0) j i

def Fits (w : Nat) (s : Bank d) : Prop := ∀ i, s i < 2^w

inductive Arg (d : Nat) where
  | zero
  | param
  | reg (i : Fin d)

def Arg.val (n : Nat) (s : Bank d) : Arg d → Nat
  | .zero => 0
  | .param => n
  | .reg i => s i

inductive Stmt (d : Nat) where
  | skip
  | add (dst : Fin d) (x y : Arg d) (carry : Bool)
  | sub (dst : Fin d) (x y : Arg d) (borrow : Bool)
  | seq (a b : Stmt d)
  | branch (x y : Arg d) (a b : Stmt d)
  | loop (x y : Arg d) (body : Stmt d)

def Stmt.set (j : Fin d) (x : Arg d) : Stmt d := .add j x .zero false
def Stmt.inc (j : Fin d) : Stmt d := .add j (.reg j) .zero true
def Stmt.dec (j : Fin d) : Stmt d := .sub j (.reg j) .zero true

/-- Exact natural-number arithmetic. Addition must fit and subtraction saturates.
    A loop derivation ends with an actual failed test. -/
inductive Runs (n w : Nat) : Stmt d → Bank d → Bank d → Prop where
  | skip {s} : Runs n w .skip s s
  | add {s j x y c} (h : Arg.val n s x + Arg.val n s y + Bool.toNat c < 2^w) :
      Runs n w (.add j x y c) s (put s j (x.val n s + y.val n s + c.toNat))
  | sub {s j x y c} : Runs n w (.sub j x y c) s (put s j (x.val n s - (y.val n s + c.toNat)))
  | seq {a b s t u} (ha : Runs n w a s t) (hb : Runs n w b t u) : Runs n w (.seq a b) s u
  | yes {x y a b s t} (h : Arg.val n s x < Arg.val n s y) (ha : Runs n w a s t) :
      Runs n w (.branch x y a b) s t
  | no {x y a b s t} (h : Arg.val n s y ≤ Arg.val n s x) (hb : Runs n w b s t) :
      Runs n w (.branch x y a b) s t
  | stop {x y a s} (h : Arg.val n s y ≤ Arg.val n s x) : Runs n w (.loop x y a) s s
  | more {x y a s t u} (h : Arg.val n s x < Arg.val n s y) (ha : Runs n w a s t)
      (hb : Runs n w (.loop x y a) t u) : Runs n w (.loop x y a) s u

inductive Query (d : Nat) where
  | lit (c : Bool)
  | inp (i : Fin d)
  | bin (op : Op) (l r : Fin d)
  | pre (a : Stmt d) (k : Query d)
  | branch (x y : Arg d) (a b : Query d)

inductive Yields (n w : Nat) : Query d → Bank d → Gate → Prop where
  | lit {c s} : Yields n w (.lit c) s (.lit c)
  | inp {i s} : Yields n w (.inp i) s (.inp (s i))
  | bin {op l r s} : Yields n w (.bin op l r) s (.bin op (s l) (s r))
  | pre {a k s t g} (ha : Runs n w a s t) (hk : Yields n w k t g) : Yields n w (.pre a k) s g
  | yes {x y a b s g} (h : Arg.val n s x < Arg.val n s y) (ha : Yields n w a s g) :
      Yields n w (.branch x y a b) s g
  | no {x y a b s g} (h : Arg.val n s y ≤ Arg.val n s x) (hb : Yields n w b s g) :
      Yields n w (.branch x y a b) s g

end CCV.Registers
