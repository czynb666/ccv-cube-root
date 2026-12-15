import CCV.Sharing.Stages
import CCV.Sharing.Patch
import CCV.Sharing.BackendDag

namespace CCV.Sharing
open Words Replay

/-- Syntax-level restriction: no data-dependent addressing or same-stage reads. -/
def Refs (n : Nat) : Expr → Prop
  | .lit _ => True
  | .var i => i < n
  | .and l r | .or l r | .xor l r => Refs n l ∧ Refs n r
  | .not l => Refs n l

theorem Refs.models {n b d : Nat} {v : Trace} {ρ : Env} {a : Bus} {e : Expr}
    (h : Refs n e) (r : Rep v ρ b d n a Expr.var) : Models v ρ b d a e e := by
  induction e with
  | lit c => exact .lit c
  | var i => exact .var (r i h)
  | and _ _ l r => exact .and (l h.1) (r h.2)
  | or _ _ l r => exact .or (l h.1) (r h.2)
  | xor _ _ l r => exact .xor (l h.1) (r h.2)
  | not _ i => exact .not (i h)

/-- Logical registers: `inputs` external bits, then `width` bits per stage. -/
structure Layers where
  inputs : Nat
  width : Nat
  height : Nat
  body : Nat → Word

namespace Layers
variable (a : Layers)

def stride : Nat := a.width * slots a.height
def count (k : Nat) : Nat := a.inputs + k*a.width
def size (k : Nat) : Nat := a.inputs + k*a.stride

def Valid (k : Nat) : Prop := ∀ t, t < k → ∀ i, i < a.width →
  Refs (a.count t) (a.body t i) ∧ (a.body t i).depth ≤ a.height

/-- Independent semantics: append a row of values. Earlier values never change. -/
def run (ρ : Env) : Nat → Env
  | 0 => ρ
  | t+1 =>
    let old := run ρ t
    fun j => if j < a.count t then old j else (a.body t (j - a.count t)).eval old

/-- The address of an old register is independent of the current stage. -/
def wire (b : Nat) (src : Bus) (j : Nat) : Nat :=
  if j < a.inputs then src j else root (b+(j-a.inputs)*slots a.height) a.height

def row (b : Nat) (src : Bus) (t : Nat) : Build Bus :=
  patches a.width a.height (a.body t) (a.wire b src)

def build (src : Bus) (k : Nat) : Build (Nat → Bus) := fun b =>
  parB k a.stride (a.row b src) b

theorem wire_row (b : Nat) (src : Bus) (t i : Nat) :
    a.wire b src (a.count t + i) = root (b+t*a.stride+i*slots a.height) a.height := by
  have h : a.inputs ≤ a.count t+i := by unfold count; omega
  rw [wire, ite_eq_right (Nat.not_lt.mpr h), count, Nat.add_assoc a.inputs,
    Nat.add_sub_cancel_left, Nat.add_mul, Nat.mul_assoc, ← Nat.add_assoc, stride]

theorem build_out (b : Nat) (src : Bus) (k t i : Nat) :
    (a.build src k b).out t i = a.wire b src (a.count t+i) := by
  rw [wire_row]; rfl

theorem build_spec {k b d : Nat} {v : Trace} {ρ : Env} {src : Bus}
    (ok : a.Valid k) (hx : Rep v ρ b d a.inputs src Expr.var) :
    Spec v b (a.build src k) (k*a.stride) (fun _ => Rep v (a.run ρ k)
      (b+k*a.stride) (d+k*(a.height+1)) (a.count k) (a.wire b src) Expr.var) := by
  let I := fun t => Rep v (a.run ρ t) (b+t*a.stride) (d+t*(a.height+1))
    (a.count t) (a.wire b src) Expr.var
  change Spec v b (parB k a.stride (a.row b src)) (k*a.stride) (fun _ => I k)
  apply Spec.stages I
  · simp only [I, run, count, Nat.zero_mul, Nat.add_zero]
    intro i hi
    rw [wire, ite_eq_left hi]
    exact hx i hi
  intro t ht ih
  have hs := patches_spec (x := a.body t) (y := a.body t) (w := a.width)
    (fun i hi => (ok t ht i hi).1.models ih) (fun i hi => (ok t ht i hi).2)
  intro hr
  obtain ⟨sz, safe, out⟩ := hs hr
  refine ⟨sz, safe, ?_⟩
  unfold I
  rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc d]
  intro j hj
  by_cases old : j < a.count t
  · have he : a.run ρ (t+1) j = a.run ρ t j := by rw [run]; exact ite_eq_left old
    have u := ih j old
    refine ⟨Nat.lt_of_lt_of_le u.lt (Nat.le_add_right _ _), ?_,
      Nat.le_trans u.depth (Nat.le_add_right _ _)⟩
    exact u.eval.trans he.symm
  · have hc : a.count (t+1) = a.count t + a.width := by
      rw [count, Nat.succ_mul, ← Nat.add_assoc, count]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt old)
    have hi : i < a.width := by omega
    have u := out i hi
    rw [wire_row]
    refine ⟨u.lt, ?_, Nat.le_trans u.depth (by omega)⟩
    change _ = a.run ρ (t+1) (a.count t+i)
    simp only [run, ite_eq_right old, Nat.add_sub_cancel_left]
    exact u.eval

def dag (k : Nat) : Dag := fromInputs a.inputs (a.build id k)

theorem dag_size (k : Nat) : (a.dag k).size = a.size k := rfl
theorem dag_inputs (k : Nat) : (a.dag k).inputs = a.inputs := rfl

theorem compiled {k : Nat} (ok : a.Valid k) (x : List Bool) :
    Safe a.inputs (a.build id k a.inputs) ∧
    Rep (dagTrace (a.dag k) x) (a.run (inputEnv x) k) (a.size k) (k*(a.height+1))
      (a.count k) (a.wire a.inputs id) Expr.var := by
  have h := a.build_spec ok (inputs_rep a.inputs (a.build id k) x)
  obtain ⟨_, hs, hu⟩ := h.run (extend_exec (inputsDag a.inputs) (a.build id k a.inputs) x)
  rw [Nat.zero_add] at hu
  exact ⟨hs,hu⟩

theorem correct {k j : Nat} (ok : a.Valid k) (x : List Bool) (hj : j < a.count k) :
    let i := a.wire a.inputs id j
    i < (a.dag k).size ∧ (a.dag k).eval x i = a.run (inputEnv x) k j ∧
    (a.dag k).depth i ≤ k*(a.height+1) := by
  have u := (a.compiled ok x).2 j hj
  exact ⟨u.lt,u.eval,u.depth⟩

#print axioms build_spec
#print axioms dag_size
#print axioms correct

end Layers
end CCV.Sharing
