import CCV.RowCursor.Front

namespace CCV.RowCursor
open Replay Sharing IndexExpr MuxCursor
open CCV.IndexExpr.Shape (dim)
open CCV.TreeCursor.Graph (front)

def original (S : Shape) (z : Nat) :=
  RowLayout.dag (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z)

def raw (S : Shape) : Code := Front.program ⟨S.w, S.n, S.m⟩ S.cap

def circuit (S : Shape) (z : Nat) :=
  RowLayout.circuit (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z)

def program (S : Shape) : Code := Front.program (front S) S.cap

theorem original_eq (S : Shape) (z : Nat) :
    original S z = Front.family ⟨S.w, S.n, S.m⟩ S.cap z := by
  have e (x : Expr 0) : dim x z = TreeCursor.Shape.value x z :=
    congrArg (fun s => x.eval z s) (funext fun j => Fin.elim0 j)
  rw [original, e S.w, e S.n, e S.m]
  rfl

theorem circuit_eq (S : Shape) (z : Nat) :
    circuit S z = Front.family (front S) S.cap z := (TreeCursor.Graph.circuit S z).symm

/-- Literal width, even for the zero-record schedule. -/
theorem original_uniform (S : Shape) :
    let a := raw S
    LogUniform a.gen (original S) a.exponent a.budget := by
  rw [funext (original_eq S)]
  exact Front.uniform _ _

/-- The physical prefix of the encoded graph uses the normalized width. -/
theorem uniform (S : Shape) :
    let a := program S
    LogUniform a.gen (circuit S) a.exponent a.budget := by
  rw [funext (circuit_eq S)]
  exact Front.uniform _ _

variable {S : Shape} {z i l r : Nat} {op : Op}

theorem raw_spec (hi : i < (original S z).size) :
    (raw S).Spec z i ((original S z).gate i) := by
  rw [original_eq] at hi ⊢
  exact Front.spec _ hi

theorem spec (hi : i < (circuit S z).size) :
    (program S).Spec z i ((circuit S z).gate i) := by
  rw [circuit_eq] at hi ⊢
  exact Front.spec _ hi

theorem lookup_runs (hi : i < (original S z).size) :
    let a := raw S
    let L := RowLayout.plan (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z)
    GateRuns a.gen (parameter z) (a.width z) (a.space z) i (RowLayout.lookupGate L i) := by
  intro a L
  have h := L.query_eq (RowLayout.plan_valid _ _ _ _) hi
  rw [RowLayout.lookupGate_eq, ← h]
  exact (raw_spec hi).runs

theorem byNumber_runs (hi : i < (circuit S z).size) :
    let a := program S
    let w := dim S.w z
    let n := dim S.n z
    let m := dim S.m z
    let cap := dim S.cap z
    GateRuns a.gen (parameter z) (a.width z) (a.space z) i
      (RowLayout.byNumber w n m cap (RowLayout.number w n m i)) := by
  intro a w n m cap
  rw [RowLayout.byNumber_eq hi]
  exact (spec hi).runs

theorem exact_peak (hi : i < (circuit S z).size) (q : Option Bool) :
    let a := program S
    let g := (circuit S z).gate i
    let s := a.gen.start (parameter z) q (word (a.width z) i)
    ∃ t, Run.iter a.gen.step s t = some (a.gen.stop g.tag (g.out (a.width z) q)) ∧
      Run.peak a.gen.step a.gen.cost s t = a.body.regs * a.width z + 1 := (spec hi).exact_peak q

/-- The two words contain absolute addresses, not just residues. -/
def Binary (a : Code) (z i : Nat) (op : Op) (l r : Nat) : Prop :=
  let W := a.width z
  let ask := fun q out => Run a.gen.step a.gen.cost (a.space z)
    (a.gen.start (parameter z) q (word W i)) (a.gen.stop (.bin op) out)
  ask none [] ∧ ask (some false) (word W l) ∧ ask (some true) (word W r) ∧
    num (word W i) = i ∧ num (word W l) = l ∧ num (word W r) = r

theorem binary_of_spec {a : Code} {D : Dag} (hi : i < D.size)
    (hs : a.Spec z i (D.gate i)) (he : D.gate i = .bin op l r) : Binary a z i op l r := by
  have fit : i < 2^(a.width z) := Nat.lt_of_lt_of_le hs.1 (Expr.fit_degree z a.radius_le)
  obtain ⟨hl,hr⟩ := D.bin_lt hi he
  rw [he] at hs
  obtain ⟨ht,hf,hs⟩ := GateRuns.bin_iff.mp hs.runs
  exact ⟨ht, hf, hs, num_word fit, num_word (Nat.lt_trans hl fit), num_word (Nat.lt_trans hr fit)⟩

theorem raw_parents (hi : i < (original S z).size) (he : (original S z).gate i = .bin op l r) :
    Binary (raw S) z i op l r := binary_of_spec hi (raw_spec hi) he

theorem parents (hi : i < (circuit S z).size) (he : (circuit S z).gate i = .bin op l r) :
    Binary (program S) z i op l r := binary_of_spec hi (spec hi) he

#print axioms original_uniform
#print axioms uniform
#print axioms lookup_runs
#print axioms byNumber_runs
#print axioms exact_peak
#print axioms raw_parents
#print axioms parents

end CCV.RowCursor
