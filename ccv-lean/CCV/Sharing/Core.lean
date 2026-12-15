import CCV.Words.Base
import CCV.Replay.Dag

namespace CCV.Sharing
open Words Replay

abbrev Bus := Nat → Nat
abbrev Env := Nat → Bool

structure Trace where
  val : Nat → Bool
  dep : Nat → Nat

structure Bit (v : Trace) (ρ : Env) (b d a : Nat) (e : Expr) : Prop where
  lt : a < b
  eval : v.val a = e.eval ρ
  depth : v.dep a ≤ d

def Rep (v : Trace) (ρ : Env) (b d w : Nat) (a : Bus) (x : Word) : Prop :=
  ∀ i, i < w → Bit v ρ b d (a i) (x i)

structure Pack (α : Type) where
  size : Nat
  gate : Nat → Gate
  out : α

abbrev Build (α : Type) := Nat → Pack α

def pureB {α : Type} (a : α) : Build α := fun _ => ⟨0, fun _ => .lit false, a⟩

def seqB {α β : Type} (p : Build α) (q : α → Build β) : Build β := fun b =>
  let c := p b
  let f := q c.out (b + c.size)
  ⟨c.size + f.size, fun i => if i < c.size then c.gate i else f.gate (i-c.size), f.out⟩

def parB {α : Type} (k n : Nat) (p : Nat → Build α) : Build (Nat → α) := fun b =>
  let c := fun i => p i (b+i*n)
  ⟨k*n, fun j => (c (j/n)).gate (j%n), fun i => (c i).out⟩

def Legal (i : Nat) (g : Gate) : Prop := g.Valid 0 i

def Eqn (v : Trace) (i : Nat) (g : Gate) : Prop :=
  v.val i = g.fold id (fun _ => false) Op.eval v.val ∧
  v.dep i = g.fold (fun _ => 0) (fun _ => 0) (fun _ x y => max x y + 1) v.dep

def Exec {α : Type} (v : Trace) (b : Nat) (p : Pack α) : Prop :=
  ∀ i, i < p.size → Legal (b+i) (p.gate i) → Eqn v (b+i) (p.gate i)

def Safe {α : Type} (b : Nat) (p : Pack α) : Prop :=
  ∀ i, i < p.size → Legal (b+i) (p.gate i)

/-- A lane can inspect at most the claimed allocation before proving exact size. -/
def Reads {α : Type} (v : Trace) (b : Nat) (p : Pack α) (n : Nat) : Prop :=
  ∀ i, i < p.size → i < n → Legal (b+i) (p.gate i) → Eqn v (b+i) (p.gate i)

def Spec {α : Type} (v : Trace) (b : Nat) (p : Build α) (n : Nat) (Q : α → Prop) : Prop :=
  Reads v b (p b) n → (p b).size = n ∧ Safe b (p b) ∧ Q (p b).out

theorem Spec.run {α : Type} {v : Trace} {b n : Nat} {p : Build α} {Q : α → Prop}
    (h : Spec v b p n Q) (e : Exec v b (p b)) : (p b).size = n ∧ Safe b (p b) ∧ Q (p b).out :=
  h (fun i hi _ => e i hi)

end CCV.Sharing
