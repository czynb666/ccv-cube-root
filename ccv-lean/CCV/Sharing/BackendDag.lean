import CCV.Sharing.Core

namespace CCV.Sharing
open Words Replay

variable {α : Type}

def dagTrace (d : Dag) (x : List Bool) : Trace := ⟨d.eval x, d.depth⟩

def inputEnv (x : List Bool) : Env := fun i => x[i]?.getD false

/-- A fragment may reference the input prefix, but may not introduce new input gates. -/
def repairGate (i : Nat) : Gate → Gate
  | .lit a => .lit a
  | .inp _ => .lit false
  | .bin op l r => if l < i ∧ r < i then .bin op l r else .lit false

theorem repairGate_legal (i : Nat) (g : Gate) : Legal i (repairGate i g) := by
  cases g with
  | lit | inp => trivial
  | bin op l r =>
    rw [repairGate]
    split
    · assumption
    · trivial

theorem repairGate_fixed {i : Nat} {g : Gate} : repairGate i g = g ↔ Legal i g := by
  constructor
  · intro h
    rw [← h]
    exact repairGate_legal _ _
  · intro h
    cases g with
    | lit => rfl
    | inp j => exact False.elim (Nat.not_lt_zero j h)
    | bin op l r => exact ite_eq_left h

theorem repairGate_illegal {i : Nat} {g : Gate} (h : ¬ Legal i g) :
    repairGate i g = .lit false := by
  cases g with
  | lit => exact False.elim (h trivial)
  | inp => rfl
  | bin op l r => exact ite_eq_right h

theorem Legal.valid {i : Nat} {g : Gate} (h : Legal i g) (inputs : Nat) :
    g.Valid inputs i := by
  cases g with
  | lit | bin => exact h
  | inp j => exact False.elim (Nat.not_lt_zero j h)

/-- Total allocation, before we know whether the source fragment is safe. -/
def extend (d : Dag) (r : Pack α) : Dag where
  size := d.size + r.size
  inputs := d.inputs
  gate i := if i < d.size then d.gate i else
    if i < d.size + r.size then repairGate i (r.gate (i - d.size)) else .lit false
  wf := by
    intro i hi
    by_cases h : i < d.size
    · rw [ite_eq_left h]
      exact d.wf i h
    · rw [ite_eq_right h, ite_eq_left hi]
      exact (repairGate_legal _ _).valid _

@[simp] theorem extend_size (d : Dag) (r : Pack α) :
    (extend d r).size = d.size + r.size := rfl

@[simp] theorem extend_inputs (d : Dag) (r : Pack α) :
    (extend d r).inputs = d.inputs := rfl

theorem extend_gate_old (d : Dag) (r : Pack α) {i : Nat} (hi : i < d.size) :
    (extend d r).gate i = d.gate i := by simp [extend, hi]

theorem extend_gate_new (d : Dag) (r : Pack α) {i : Nat} (hi : i < r.size) :
    (extend d r).gate (d.size + i) = repairGate (d.size + i) (r.gate i) := by
  simp [extend, hi, Nat.not_lt.mpr (Nat.le_add_right d.size i)]

theorem extend_exact_iff (d : Dag) (r : Pack α) :
    (∀ i, i < r.size → (extend d r).gate (d.size + i) = r.gate i) ↔ Safe d.size r := by
  constructor
  · intro h i hi
    exact repairGate_fixed.mp ((extend_gate_new d r hi).symm.trans (h i hi))
  · intro h i hi
    exact (extend_gate_new d r hi).trans (repairGate_fixed.mpr (h i hi))

theorem extend_eval_old (d : Dag) (r : Pack α) (x : List Bool) {i : Nat} (hi : i < d.size) :
    (extend d r).eval x i = d.eval x i := by
  apply d.eval_unique x ((extend d r).eval x) _ hi
  intro j hj
  rw [(extend d r).eval_eq x (show j < (extend d r).size by rw [extend_size]; omega),
    extend_gate_old d r hj]

theorem extend_depth_old (d : Dag) (r : Pack α) {i : Nat} (hi : i < d.size) :
    (extend d r).depth i = d.depth i := by
  apply d.table_unique (fun _ => 0) (fun _ => 0) (fun _ a b => max a b + 1)
    (extend d r).depth _ hi
  intro j hj
  rw [(extend d r).depth_eq (show j < (extend d r).size by rw [extend_size]; omega),
    extend_gate_old d r hj]

theorem Bit.extend {d : Dag} {x : List Bool} {ρ : Env} {k a : Nat} {e : Expr}
    (h : Bit (dagTrace d x) ρ d.size k a e) (r : Pack α) :
    Bit (dagTrace (extend d r) x) ρ d.size k a e :=
  ⟨h.lt, (extend_eval_old d r x h.lt).trans h.eval,
    Nat.le_trans (Nat.le_of_eq (extend_depth_old d r h.lt)) h.depth⟩

theorem Rep.extend {d : Dag} {x : List Bool} {ρ : Env} {k w : Nat} {a : Bus} {y : Word}
    (h : Rep (dagTrace d x) ρ d.size k w a y) (r : Pack α) :
    Rep (dagTrace (extend d r) x) ρ d.size k w a y :=
  fun i hi => (h i hi).extend r

/-- No safety assumption: `Exec` demands equations only at legal source gates. -/
theorem extend_exec (d : Dag) (r : Pack α) (x : List Bool) :
    Exec (dagTrace (extend d r) x) d.size r := by
  intro i hi h
  have lt : d.size + i < (extend d r).size := by rw [extend_size]; omega
  have he := (extend d r).eval_eq x lt
  have hd := (extend d r).depth_eq lt
  rw [extend_gate_new d r hi, repairGate_fixed.mpr h] at he hd
  refine ⟨he.trans ?_, hd⟩
  generalize r.gate i = g at h ⊢
  cases g with
  | lit | bin => rfl
  | inp j => exact False.elim (Nat.not_lt_zero j h)

abbrev compile (d : Dag) (p : Build α) : Dag := extend d (p d.size)

theorem compile_spec {d : Dag} {p : Build α} {x : List Bool} {n : Nat} {Q : α → Prop}
    (h : Spec (dagTrace (compile d p) x) d.size p n Q) :
    (compile d p).size = d.size + n ∧ Safe d.size (p d.size) ∧
    (∀ i, i < n → (compile d p).gate (d.size + i) = (p d.size).gate i) ∧ Q (p d.size).out := by
  obtain ⟨hn, hs, hq⟩ := h.run (extend_exec d (p d.size) x)
  refine ⟨congrArg (d.size + ·) hn, hs, ?_, hq⟩
  rw [← hn]
  exact (extend_exact_iff d _).mpr hs

def inputsDag (m : Nat) : Dag where
  size := m
  inputs := m
  gate := Gate.inp
  wf := fun _ hi => hi

abbrev fromInputs (m : Nat) (p : Build α) : Dag := compile (inputsDag m) p

theorem inputsDag_rep (m : Nat) (x : List Bool) :
    Rep (dagTrace (inputsDag m) x) (inputEnv x) m 0 m id Expr.var := by
  intro i hi
  exact ⟨hi, (inputsDag m).eval_inp x hi rfl,
    Nat.le_of_eq ((inputsDag m).depth_inp hi rfl)⟩

theorem inputs_rep (m : Nat) (p : Build α) (x : List Bool) :
    Rep (dagTrace (fromInputs m p) x) (inputEnv x) m 0 m id Expr.var :=
  (inputsDag_rep m x).extend (p m)

theorem fromInputs_spec {m n : Nat} {p : Build α} {x : List Bool} {Q : Trace → α → Prop}
    (h : ∀ v, Rep v (inputEnv x) m 0 m id Expr.var → Spec v m p n (Q v)) :
    (fromInputs m p).size = m + n ∧ Safe m (p m) ∧
    (∀ i, i < n → (fromInputs m p).gate (m + i) = (p m).gate i) ∧
    Q (dagTrace (fromInputs m p) x) (p m).out :=
  compile_spec (d := inputsDag m) (p := p) (x := x) (h _ (inputs_rep m p x))

#print axioms repairGate_illegal
#print axioms extend_exact_iff
#print axioms extend_eval_old
#print axioms extend_depth_old
#print axioms Rep.extend
#print axioms extend_exec
#print axioms compile_spec
#print axioms inputs_rep
#print axioms fromInputs_spec

end CCV.Sharing
