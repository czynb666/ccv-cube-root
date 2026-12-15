import CCV.Lift.Block
import CCV.Lift.History

namespace CCV.Lift

open CCV.Model

/-- `ports.used` records logical consumption; only `rows` are evaluated. -/
structure Net (l : Lang) where
  rows : List (Row l)
  ports : Store Nat

variable {l : Lang} {γ α V : Type}

def Net.empty : Net l := ⟨[], Store.empty⟩

def Net.append (n : Net l) (ps : List Nat) (b : Block l) : Net l :=
  let t := b.flatten n.ports.out n.rows
  ⟨t.1, n.ports.push ps t.2⟩

def Net.sample (n : Net l) (A : Alg l V) (p : Nat) : Option V :=
  (n.ports.out p).bind (read A n.rows)

def extendNet (refs : γ → List Nat) (emit : γ → Block l) (n : Net l) (gs : List γ) : Net l :=
  gs.foldl (fun a g => a.append (refs g) (emit g)) n

/-- No simulation of the source kernel is part of this compiler. -/
def compile (refs : γ → List Nat) (emit : γ → Block l) (gs : List γ) : Net l :=
  extendNet refs emit Net.empty gs

variable (refs : γ → List Nat) (emit : γ → Block l)

theorem compile_append (gs hs : List γ) :
    compile refs emit (gs ++ hs) = extendNet refs emit (compile refs emit gs) hs := by
  simp only [compile, extendNet, List.foldl_append]

theorem compile_snoc (gs : List γ) (g : γ) :
    compile refs emit (gs ++ [g]) = (compile refs emit gs).append (refs g) (emit g) := by
  rw [compile_append]; rfl

theorem extendNet_info (n : Net l) (gs : List γ) :
    (extendNet refs emit n gs).rows.length = n.rows.length + (gs.map (Block.size ∘ emit)).sum ∧
    (extendNet refs emit n gs).ports.time = n.ports.time + gs.length ∧
    (extendNet refs emit n gs).ports.used = n.ports.used ++ gs.flatMap refs := by
  induction gs generalizing n with
  | nil => simp [extendNet]
  | cons g gs ih =>
    change (extendNet refs emit (n.append (refs g) (emit g)) gs).rows.length = _ ∧
      (extendNet refs emit (n.append (refs g) (emit g)) gs).ports.time = _ ∧
      (extendNet refs emit (n.append (refs g) (emit g)) gs).ports.used = _
    obtain ⟨r, t, u⟩ := ih (n.append (refs g) (emit g))
    rw [r, t, u]
    simp [Net.append, Block.flatten_length, Nat.add_assoc, Nat.add_comm 1]

theorem compile_rows (gs : List γ) :
    (compile refs emit gs).rows.length = (gs.map (Block.size ∘ emit)).sum := by
  simpa [compile, Net.empty] using (extendNet_info refs emit Net.empty gs).1

theorem compile_time (gs : List γ) : (compile refs emit gs).ports.time = gs.length := by
  simpa [compile, Net.empty, Store.empty] using (extendNet_info refs emit Net.empty gs).2.1

theorem compile_used (gs : List γ) :
    (compile refs emit gs).ports.used = gs.flatMap refs := by
  simpa [compile, Net.empty, Store.empty] using (extendNet_info refs emit Net.empty gs).2.2

theorem compile_bound (gs : List γ) {k : Nat} (cost : ∀ g, Block.size (emit g) ≤ k) :
    (compile refs emit gs).rows.length ≤ k * gs.length := by
  rw [compile_rows]
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.length_cons, Nat.mul_succ]
    rw [Nat.add_comm (k * gs.length)]
    exact Nat.add_le_add (cost g) ih

theorem extendNet_prefix (n : Net l) (gs : List γ) :
    n.rows <+: (extendNet refs emit n gs).rows ∧
    ∀ p < 2 * n.ports.time, (extendNet refs emit n gs).ports.out p = n.ports.out p := by
  induction gs generalizing n with
  | nil => exact ⟨⟨[], by simp [extendNet]⟩, fun _ _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨hr, hp⟩ := ih (n.append (refs g) (emit g))
    refine ⟨((emit g).flatten_prefix n.ports.out n.rows).trans hr, ?_⟩
    intro p hb
    exact (hp p (by simp [Net.append]; omega)).trans (n.ports.push_old _ _ hb)

theorem compile_prefix (gs hs : List γ) :
    (compile refs emit gs).rows <+: (compile refs emit (gs ++ hs)).rows ∧
    ∀ p < 2 * gs.length,
      (compile refs emit (gs ++ hs)).ports.out p = (compile refs emit gs).ports.out p := by
  rw [compile_append]
  simpa only [compile_time] using extendNet_prefix refs emit (compile refs emit gs) hs

variable {K : Kernel γ α} {emit : γ → Block l} {gs hs : List γ} {s : Store α}

/-- This is a local syntactic side condition, independent of numerical laws. -/
def Matches (K : Kernel γ α) (emit : γ → Block l) : Prop :=
  ∀ g w z, K.eval g w = some z →
    (emit g).1.isSome = z.1.isSome ∧ (emit g).2.isSome = z.2.isSome

structure Compiled (K : Kernel γ α) (emit : γ → Block l) (A : Alg l V)
    (gs : List γ) (s : Store α) : Prop where
  trace : K.Trace gs s
  topo : Topo (compile K.refs emit gs).rows
  port : ∀ p, Located A (compile K.refs emit gs).rows (s.out p)
    ((compile K.refs emit gs).ports.out p) ((numeric K emit A gs).out p)

theorem compile_correct (A : Alg l V) (h : K.Trace gs s) (scope : Scoped K emit)
    (shape : Matches K emit) : Compiled K emit A gs s := by
  induction h with
  | empty => exact ⟨.empty, topo_nil, fun _ => ⟨rfl, (fun _ e => by cases e), rfl⟩⟩
  | @snoc pre u g z tr e ih =>
    let n := compile K.refs emit pre
    have hp : Inputs A n.ports.out n.rows (numeric K emit A pre).out (emit g).refs := by
      intro p h
      obtain ⟨a, ha⟩ := (e.live p (scope g p h)).1
      exact (ih.port p).address ha
    obtain ⟨top, left, right⟩ := (emit g).flatten_spec ih.topo hp
    obtain ⟨hl, hr⟩ := shape g u.out z e.result
    refine ⟨.snoc tr e, by rw [compile_snoc]; exact top, ?_⟩
    intro p
    rw [compile_snoc, History.numeric_snoc]
    have ht := (History.numeric_shape tr emit A).1
    simp only [Net.append, Store.push, compile_time, ht, tr.time]
    split
    · exact left.relabel hl
    · split
      · exact right.relabel hr
      · exact (ih.port p).extend ((emit g).flatten_prefix n.ports.out n.rows)

variable {A : Alg l V}

theorem Compiled.sample (h : Compiled K emit A gs s) (p : Nat) :
    (compile K.refs emit gs).sample A p = (numeric K emit A gs).out p := (h.port p).result

theorem Compiled.prefix_sample (h : Compiled K emit A gs s) (hs : List γ)
    {p : Nat} (hp : p < 2 * gs.length) :
    (compile K.refs emit (gs ++ hs)).sample A p = (compile K.refs emit gs).sample A p := by
  obtain ⟨hr, ho⟩ := compile_prefix K.refs emit gs hs
  rw [h.sample, Net.sample, ho p hp]
  exact ((h.port p).extend hr).result

theorem Compiled.live (h : Compiled K emit A gs s) (p : Nat) :
    (compile K.refs emit gs).ports.Live p ↔ s.Live p := by
  simp only [Store.Live, compile_used, h.trace.used]
  have hs := (h.port p).shape
  cases ho : (compile K.refs emit gs).ports.out p <;> cases hs' : s.out p <;>
    simp [ho, hs'] at hs ⊢

#print axioms compile_rows
#print axioms compile_bound
#print axioms compile_correct
#print axioms Compiled.prefix_sample

end CCV.Lift
