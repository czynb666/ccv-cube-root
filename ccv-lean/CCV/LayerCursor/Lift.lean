import CCV.LayerCursor.Recode

namespace CCV.LayerCursor
open IndexExpr Replay Sharing MuxCursor
open IndexExpr.Shape (dim)

/-- Only the original DAG is queried in the source specification. -/
def Source (S : Shape) (a : Code) (z : Nat) : Prop :=
  ∀ i, i < (S.family z).size → a.Spec z i ((S.family z).gate i)

namespace Lift

def extent (S : Shape) := graphSize S.w S.n S.m S.cap
def degree (S : Shape) := S.degree + 1 + S.degree

/-- The code and its width requirement do not depend on the number of
    layers. The latter restricts the legal IDs, not the answer at an ID. -/
def program (S : Shape) (a : Code) := Recode.lift a (extent S) (degree S)
def space (S : Shape) (a : Code) (k : Nat) := (program S a).body.regs*k+1

theorem extent_eq (S : Shape) (z : Nat) : dim (extent S) z = (S.family z).size :=
  eval_graphSize S.w S.n S.m S.cap z (fun _ => 0)

theorem degree_le (S : Shape) (a : Code) : degree S ≤ (program S a).exponent :=
  Nat.le_trans (Recode.radius_le a (extent S) (degree S)) (program S a).radius_le

theorem base_le (S : Shape) (a : Code) : S.degree ≤ (program S a).exponent :=
  Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right ..)) (degree_le S a)

private theorem copy_size {C : Dag} {z r : Nat} (h : C.size ≤ (z+2)^r) (d : Nat) :
    (BooleanGraph.bounded C d).size ≤ (z+2)^(r+1+r) := by
  have ht : BooleanGraph.height C d ≤ C.size := Nat.min_le_right _ _
  have hp : 0 < (z+2)^r := Nat.pow_pos (by omega)
  have hm := Nat.mul_le_mul_left ((z+2)^r) (by omega : 2 ≤ z+2)
  rw [Nat.pow_add, Nat.pow_succ]
  exact Nat.mul_le_mul (by omega : BooleanGraph.height C d+1 ≤ (z+2)^r*(z+2)) h

theorem gates (S : Shape) (z d : Nat) :
    (BooleanGraph.bounded (S.family z) d).size ≤ (z+2)^degree S := copy_size (S.gates z) d

theorem inputs_eq (C : Dag) (d : Nat) : (BooleanGraph.bounded C d).inputs = C.inputs := rfl

theorem gate_eq (C : Dag) (d i : Nat) : (BooleanGraph.bounded C d).gate i =
    BooleanGraph.copy C.size (i/C.size) (C.gate (i%C.size)) := rfl

variable {S : Shape} {a : Code} {z d i k : Nat}

theorem valid (hi : i < (BooleanGraph.bounded (S.family z) d).size) :
    i % (S.family z).size < (S.family z).size := by
  change i < _ * (S.family z).size at hi
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun he => by rw [he, Nat.mul_zero] at hi; omega)

theorem spec (hi : i < (BooleanGraph.bounded (S.family z) d).size)
    (hs : a.Spec z (i % (S.family z).size) ((S.family z).gate (i % (S.family z).size))) :
    (program S a).Spec z i ((BooleanGraph.bounded (S.family z) d).gate i) := by
  have step := Recode.spec a (extent S) (degree S) (Nat.lt_of_lt_of_le hi (gates S z d))
    (g := (S.family z).gate (i % (S.family z).size))
  rw [extent_eq] at step
  rw [gate_eq]
  exact step hs

theorem of_source (hs : Source S a z) (hi : i < (BooleanGraph.bounded (S.family z) d).size) :
    (program S a).Spec z i ((BooleanGraph.bounded (S.family z) d).gate i) :=
  spec hi (hs _ (valid hi))

theorem implements (hs : Source S a z) (hk : (program S a).exponent ≤ k) (d : Nat) :
    Implements (program S a).gen (parameter z) (BooleanGraph.bounded (S.family z) d)
      (k * sizeBits z) (space S a k * sizeBits z) :=
  ⟨Nat.le_trans (gates S z d) (Expr.fit_degree z (Nat.le_trans (degree_le S a) hk)),
   by rw [inputs_eq]; exact Nat.le_trans (S.inputs_le z) (Expr.fit_degree z (Nat.le_trans (base_le S a) hk)),
   fun _ hi => (of_source hs hi).runs_of_le hk⟩

/-- The gate machine stays fixed even if the bound varies. Output pin
    computation, unlike gate computation, needs an actual expression for it. -/
theorem uniform (hs : ∀ z, Source S a z) (hk : (program S a).exponent ≤ k) (d : Nat → Nat) :
    LogUniform (program S a).gen (fun z => BooleanGraph.bounded (S.family z) (d z)) k
      (space S a k) :=
  ⟨fun z => Nat.le_trans (gates S z (d z))
     (Nat.pow_le_pow_right (by omega) (Nat.le_trans (degree_le S a) hk)),
   fun z => Nat.le_trans (Nat.le_of_eq (inputs_eq _ _)) (Nat.le_trans (S.inputs_le z)
     (Nat.pow_le_pow_right (by omega) (Nat.le_trans (base_le S a) hk))),
   fun z => (implements (hs z) hk (d z)).generator⟩

theorem exact_peak (hs : Source S a z) (hk : (program S a).exponent ≤ k)
    (hi : i < (BooleanGraph.bounded (S.family z) d).size) (q : Option Bool) :
    let b := program S a
    let w := k * sizeBits z
    let s := b.gen.start (parameter z) q (word w i)
    let g := (BooleanGraph.bounded (S.family z) d).gate i
    ∃ t, Run.iter b.gen.step s t = some (b.gen.stop g.tag (g.out w q)) ∧
      Run.peak b.gen.step b.gen.cost s t = b.body.regs*w+1 :=
  TreeCursor.Loop.exact_peak hk (of_source hs hi).1 (of_source hs hi).2 q

#print axioms spec
#print axioms implements
#print axioms uniform
#print axioms exact_peak

end Lift
end CCV.LayerCursor
