import CCV.Encoding.Budget
import CCV.Sharing.Patch
import CCV.Sharing.BackendDag

namespace CCV.Encoding.Circuit

open Words Sharing Replay

/-- Out-of-range variables denote the zeros beyond a finite input tape. -/
def clip (a : Nat) : Expr → Expr
  | .lit b => .lit b
  | .var i => if i < a then .var i else .lit false
  | .and l r => .and (clip a l) (clip a r)
  | .or l r => .or (clip a l) (clip a r)
  | .xor l r => .xor (clip a l) (clip a r)
  | .not l => .not (clip a l)

variable {a d i : Nat} {v : Trace} {ρ : Env} {xs : List Bool} {es : List Expr} {e : Expr}

theorem clip_depth (a : Nat) (e : Expr) : (clip a e).depth = e.depth := by
  induction e <;> simp_all only [clip, Expr.depth]
  split <;> rfl

theorem clip_eval (hx : xs.length ≤ a) (e : Expr) :
    (clip a e).eval (inputEnv xs) = e.eval (codeInput xs) := by
  induction e with
  | var i =>
    unfold clip
    split
    · rfl
    · simp [Expr.eval, codeInput, List.getElem?_eq_none (show xs.length ≤ i by omega)]
  | _ => simp_all only [clip, Expr.eval]

theorem clip_models (h : Rep v ρ a 0 a id Expr.var) (e : Expr) :
    Models v ρ a 0 id (clip a e) (clip a e) := by
  induction e with
  | lit b => exact .lit b
  | var i =>
    rw [clip]
    split
    · exact .var (h i ‹_›)
    · exact .lit false
  | and _ _ l r => exact .and l r
  | or _ _ l r => exact .or l r
  | xor _ _ l r => exact .xor l r
  | not _ l => exact .not l

def bus (a : Nat) (es : List Expr) : Word := fun i => clip a (es[i]?.getD (.lit false))

def build (a d : Nat) (es : List Expr) := patches es.length d (bus a es) id

def dag (a d : Nat) (es : List Expr) := fromInputs a (build a d es)

def address (a d i : Nat) := root (a + i * slots d) d

theorem dag_size (a d : Nat) (es : List Expr) :
    (dag a d es).size = a + es.length * slots d := rfl

theorem dag_inputs (a d : Nat) (es : List Expr) : (dag a d es).inputs = a := rfl

theorem bus_shallow (a : Nat) (h : ∀ e ∈ es, e.depth ≤ d) : Shallow es.length (bus a es) d := by
  intro i hi
  rw [bus, clip_depth, List.getElem?_eq_getElem hi]
  exact h _ (List.getElem_mem hi)

theorem build_spec (h : ∀ e ∈ es, e.depth ≤ d) (a : Nat) (xs : List Bool) :
    Safe a (build a d es a) ∧
    Rep (dagTrace (dag a d es) xs) (inputEnv xs) (a + es.length * slots d) (d+1)
      es.length (address a d) (bus a es) := by
  have hh := patches_spec (w := es.length) (x := bus a es) (y := bus a es)
    (fun i _ => clip_models (inputs_rep a (build a d es) xs) (es[i]?.getD (.lit false)))
    (bus_shallow a h)
  rw [Nat.zero_add] at hh
  have spec := compile_spec (d := inputsDag a) (p := build a d es) (x := xs) hh
  exact ⟨spec.2.1, spec.2.2.2⟩

theorem output_spec (h : ∀ e ∈ es, e.depth ≤ d) (he : es[i]? = some e) (hx : xs.length ≤ a) :
    address a d i < (dag a d es).size ∧
    (dag a d es).depth (address a d i) ≤ d + 1 ∧
    (dag a d es).eval xs (address a d i) = e.eval (codeInput xs) := by
  have hi := (List.getElem?_eq_some_iff.mp he).choose
  have hb := (build_spec h a xs).2 i hi
  refine ⟨hb.lt, hb.depth, hb.eval.trans ?_⟩
  rw [bus, he]
  exact clip_eval hx e

theorem output_mem (h : ∀ e ∈ es, e.depth ≤ d) (he : e ∈ es) (a : Nat) :
    ∃ q, q < (dag a d es).size ∧ (dag a d es).depth q ≤ d + 1 ∧
      ∀ xs : List Bool, xs.length ≤ a → (dag a d es).eval xs q = e.eval (codeInput xs) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hv := output_spec h hi (show ([] : List Bool).length ≤ a from Nat.zero_le _)
  exact ⟨address a d i, hv.1, hv.2.1, fun xs hx => (output_spec h hi hx).2.2⟩

#print axioms build_spec
#print axioms output_spec

end CCV.Encoding.Circuit
