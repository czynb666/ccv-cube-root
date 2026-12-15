import CCV.Model.Semantics

namespace CCV.Lift

open CCV.Model

structure Lang where
  Src : Type
  Un : Type
  Bin : Type

structure Alg (l : Lang) (V : Type) where
  src : l.Src → V
  un : l.Un → V → V
  bin : l.Bin → V → V → V

/-- A local template can refer to earlier external ports but cannot inspect a
semantic value, a loss certificate, or the output of the current gate. -/
inductive Expr (l : Lang) where
  | port (p : Nat)
  | src (a : l.Src)
  | un (a : l.Un) (e : Expr l)
  | bin (a : l.Bin) (e f : Expr l)

variable {l : Lang} {γ α V L : Type}

def Expr.size : Expr l → Nat
  | .port _ => 0
  | .src _ => 1
  | .un _ e => e.size + 1
  | .bin _ e f => e.size + f.size + 1

def Expr.refs : Expr l → List Nat
  | .port p => [p]
  | .src _ => []
  | .un _ e => e.refs
  | .bin _ e f => e.refs ++ f.refs

def Expr.eval (e : Expr l) (A : Alg l V) (v : Nat → Option V) : Option V :=
  match e with
  | .port p => v p
  | .src a => some (A.src a)
  | .un a u => (u.eval A v).map (A.un a)
  | .bin a u w => (u.eval A v).bind fun b => (w.eval A v).map (A.bin a b)

abbrev Pair (T : Type) := Option T × Option T

def outputs {T : Type} (z : Pair T) : List T := z.1.toList ++ z.2.toList

abbrev Block (l : Lang) := Pair (Expr l)

def Block.size (b : Block l) : Nat := b.1.elim 0 Expr.size + b.2.elim 0 Expr.size

def Block.refs (b : Block l) : List Nat := b.1.elim [] Expr.refs ++ b.2.elim [] Expr.refs

def Block.eval (b : Block l) (A : Alg l V) (v : Nat → Option V) : Pair V :=
  (b.1.bind (fun e => e.eval A v), b.2.bind (fun e => e.eval A v))

def Scoped (K : Kernel γ α) (emit : γ → Block l) : Prop :=
  ∀ g p, p ∈ Block.refs (emit g) → p ∈ K.refs g

inductive Linked (P : α → V → L → Prop) : Option α → Option V → Option L → Prop where
  | absent : Linked P none none none
  | present {a b c} : P a b c → Linked P (some a) (some b) (some c)

/-- The relation `T` sees each consumed payload once, even if a template uses
one address in several places. The two certificate outputs are chosen jointly. -/
def Local (K : Kernel γ α) (emit : γ → Block l) (A : Alg l V)
    (P : α → V → L → Prop) (T : γ → List L → List L → Prop) : Prop :=
  ∀ g w z, K.eval g w = some z → ∀ (v : Nat → Option V) (d : Nat → Option L),
    (∀ p ∈ K.refs g, ∃ a b c, w p = some a ∧ v p = some b ∧ d p = some c ∧ P a b c) →
    ∃ y : Pair L, Linked P z.1 (Block.eval (emit g) A v).1 y.1 ∧
      Linked P z.2 (Block.eval (emit g) A v).2 y.2 ∧
      T g ((K.refs g).filterMap d) (outputs y)

def numeric (K : Kernel γ α) (emit : γ → Block l) (A : Alg l V) (gs : List γ) : Store V :=
  gs.foldl (fun v g => v.push (K.refs g) (Block.eval (emit g) A v.out)) Store.empty

end CCV.Lift
