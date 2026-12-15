import CCV.Lift.Syntax

namespace CCV.Lift.Mixed

open CCV.Model

/- Scalars use the embedding t ↦ tI, so the two sorts of ports have one
   carrier. The first argument of scale is always a scalar. `onSupport S C`
   means C is PSD and its support projection is exactly S. -/
structure Ops (N : Nat) (V : Type) where
  num : Nat → V
  add : V → V → V
  sub : V → V → V
  scale : V → V → V
  inv : V → V
  P : Fin N → V
  hat : V → V
  perm : (Fin N → Fin N) → V → V
  ellP : Fin N → V → V
  ellQ : Fin N → V → V
  compress : V → V → V
  pinv : V → V
  onSupport : V → V → Prop
  le : V → V → Prop
  det : V → V
  max : V → V → V

variable {N : Nat} {V : Type}

namespace Ops

variable (A : Ops N V)

def I := A.num 1
def compl (s : V) := A.sub A.I s
def Q (i : Fin N) := A.compl (A.P i)
def sigma := A.scale (A.num N) (A.inv (A.num (2 * (N - 1))))

def proj : Val N → V
  | .bit false | .plane .bot => A.num 0
  | .bit true | .plane .top => A.I
  | .plane (.atom i) => A.P i

def factor : Val N → V
  | .bit _ => A.I
  | .plane _ => A.sigma

def seed (t : Val N) (r s : V) : V :=
  A.add (A.scale r (A.proj t)) (A.scale s (A.compl (A.proj t)))

def pack (i j : Fin N) (a b : V) : V :=
  A.add (A.scale a (A.P i)) (A.scale b (A.P j))

end Ops

/-- Identifies one raw output, not just its gate. -/
inductive Form (N : Nat) where
  | neg | dual | meet | join
  | pack (i j : Fin N)
  | splitP (i : Fin N)
  | splitQ (i : Fin N)

namespace Ops

variable (A : Ops N V)

def raw (f : Form N) (a b : V) : V :=
  match f with
  | .neg => A.inv a
  | .dual => A.scale A.sigma (A.hat (A.inv a))
  | .meet => A.inv (A.add (A.inv a) (A.inv b))
  | .join => A.add a b
  | .pack i j => A.pack i j a b
  | .splitP i => A.inv (A.ellP i (A.inv a))
  | .splitQ i => A.scale (A.inv A.sigma) (A.ellQ i a)

/-- Fixed row parameter, independent of the input assignment and scale. -/
def lc (f : Form N) : V := A.compl (A.inv (A.add (A.raw f A.I A.I) A.I))

def correct (R : V) (f : Form N) (a : V) : V :=
  A.inv (A.add (A.inv (A.add a (A.inv R))) (A.scale (A.inv R) (A.lc f)))

end Ops

inductive Source where
  | high | low

inductive Linear (N : Nat) where
  | dual
  | perm (f : Fin N → Fin N)
  | ellP (i : Fin N)
  | scaledQ (i : Fin N)

inductive Unary (N : Nat) where
  | inv
  | lin (op : Linear N)

inductive Binary (N : Nat) where
  | seed (t : Val N)
  | add
  | pack (i j : Fin N)
  | addLc (f : Form N)

def lang (N : Nat) : Lang := ⟨Source, Unary N, Binary N⟩

def alg (A : Ops N V) (R : V) : Alg (lang N) V where
  src
    | .high => R
    | .low => A.inv R
  un
    | .inv => A.inv
    | .lin .dual => fun a => A.scale A.sigma (A.hat a)
    | .lin (.perm f) => A.perm f
    | .lin (.ellP i) => A.ellP i
    | .lin (.scaledQ i) => fun a => A.scale (A.inv A.sigma) (A.ellQ i a)
  bin
    | .seed t => A.seed t
    | .add => A.add
    | .pack i j => A.pack i j
    | .addLc f => fun a s => A.add a (A.scale s (A.lc f))

def seed (t : Val N) : Expr (lang N) := .bin (.seed t) (.src .high) (.src .low)

def rawExpr (f : Form N) (p q : Nat) : Expr (lang N) :=
  match f with
  | .neg => .un .inv (.port p)
  | .dual => .un (.lin .dual) (.un .inv (.port p))
  | .meet => .un .inv (.bin .add (.un .inv (.port p)) (.un .inv (.port q)))
  | .join => .bin .add (.port p) (.port q)
  | .pack i j => .bin (.pack i j) (.port p) (.port q)
  | .splitP i => .un .inv (.un (.lin (.ellP i)) (.un .inv (.port p)))
  | .splitQ i => .un (.lin (.scaledQ i)) (.port p)

/-- This constructor forces the row parameter and raw subtree to use the
same output tag. The two low sources are counted separately. -/
def out (f : Form N) (p q : Nat) : Expr (lang N) :=
  .un .inv (.bin (.addLc f) (.un .inv (.bin .add (rawExpr f p q) (.src .low))) (.src .low))

def compare (p q : Nat) : Block (lang N) :=
  (some (out .meet p q), some (out .join p q))

def emit (x : Nat → Bool) : Gate N → Block (lang N)
  | .pad | .drop _ => (none, none)
  | .input i => (some (seed (.bit (x i))), none)
  | .const b => (some (seed (.bit b)), none)
  | .load u => (some (seed (.plane u)), none)
  | .copy p => (some (.port p), none)
  | .perm f p => (some (.un (.lin (.perm f)) (.port p)), none)
  | .neg p => (some (out .neg p p), none)
  | .dual p => (some (out .dual p p), none)
  | .cmp p q | .meetJoin p q => compare p q
  | .pack i j p q => (some (out (.pack i j) p q), none)
  | .split i p => (some (out (.splitP i) p p), some (out (.splitQ i) p p))

def rows : Gate N → Nat
  | .pad | .drop _ | .copy _ => 0
  | .input _ | .const _ | .load _ => 3
  | .perm .. => 1
  | .neg _ | .pack .. => 7
  | .dual _ => 8
  | .cmp .. | .meetJoin .. => 17
  | .split .. => 16

theorem size_eq (x : Nat → Bool) (g : Gate N) : Block.size (emit x g) = rows g := by
  cases g <;> rfl

theorem size_le (x : Nat → Bool) (g : Gate N) : Block.size (emit x g) ≤ 17 := by
  rw [size_eq]
  cases g <;> simp [rows]

def reads : Gate N → List Nat
  | .drop _ => []
  | .cmp p q | .meetJoin p q => [p, q, p, q]
  | .split _ p => [p, p]
  | g => g.refs

theorem refs_eq (x : Nat → Bool) (g : Gate N) : Block.refs (emit x g) = reads g := by
  cases g <;> rfl

theorem «scoped» (N : Nat) (x : Nat → Bool) : Scoped (mixed N x) (emit x) := by
  intro g p
  rw [refs_eq]
  change p ∈ reads g → p ∈ g.refs
  cases g <;> simp [reads, Gate.refs] <;> grind

theorem eval_seed (A : Ops N V) (R : V) (v : Nat → Option V) (t : Val N) :
    (seed t).eval (alg A R) v = some (A.seed t R (A.inv R)) := rfl

theorem eval_out (A : Ops N V) (R : V) (f : Form N) {v : Nat → Option V}
    {p q : Nat} {a b : V} (hp : v p = some a) (hq : v q = some b) :
    (out f p q).eval (alg A R) v = some (A.correct R f (A.raw f a b)) := by
  cases f <;> simp only [out, rawExpr, Expr.eval, hp, hq, Option.map_some, Option.bind_some] <;> rfl

/-- No spectral estimates are needed for normalization. -/
structure UnitLaws (A : Ops N V) : Prop where
  inv : A.inv A.I = A.I
  scale : ∀ z, A.scale A.I z = z
  compl : ∀ z, A.add z (A.compl z) = A.I

theorem seed_unit {A : Ops N V} (h : UnitLaws A) (v : Nat → Option V) (t : Val N) :
    (seed t).eval (alg A A.I) v = some A.I := by
  rw [eval_seed, Ops.seed, h.inv, h.scale, h.scale, h.compl]

theorem out_unit {A : Ops N V} (h : UnitLaws A) (f : Form N)
    {v : Nat → Option V} {p q : Nat} (hp : v p = some A.I) (hq : v q = some A.I) :
    (out f p q).eval (alg A A.I) v = some A.I := by
  rw [eval_out A _ _ hp hq, Ops.correct, Ops.lc, h.inv, h.scale, h.compl, h.inv]

#print axioms size_eq
#print axioms size_le
#print axioms refs_eq
#print axioms «scoped»
#print axioms eval_out
#print axioms seed_unit
#print axioms out_unit

end CCV.Lift.Mixed
