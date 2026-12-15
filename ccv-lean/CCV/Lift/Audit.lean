import CCV.Lift.Bridge

namespace CCV.Lift

open CCV.Model

variable {l : Lang} {γ α V L : Type} {K : Kernel γ α} {emit : γ → Block l} {g : γ}
  {gs hs : List γ} {s : Store α} {A : Alg l V} {P : α → V → L → Prop}
  {T : γ → List L → List L → Prop} {d : Store L}

/-- Three simultaneous local equations in the final archives. The middle
equation uses forward evaluation of the numbered rows, not a replay oracle. -/
theorem Certified.equation (h : Certified K emit A P T (gs ++ g :: hs) s d) :
    let sample := (compile K.refs emit (gs ++ g :: hs)).sample A
    let k := 2 * gs.length
    K.eval g s.out = some (s.out k, s.out (k+1)) ∧
    Block.eval (emit g) A sample = (sample k, sample (k+1)) ∧
    ((K.refs g).filterMap d.out).length = (K.refs g).length ∧
    T g ((K.refs g).filterMap d.out) (outputs (d.out k, d.out (k+1))) := by
  refine ⟨h.compiled.trace.equation.2, ?_, h.history.equation.2⟩
  rw [funext h.compiled.sample]
  exact History.numeric_equation h.compiled.trace h.template.scope A

/-- Each consumed occurrence has a row strictly before the start of its
block. Its row address and certificate can still be read in the final net. -/
theorem Certified.input (h : Certified K emit A P T (gs ++ g :: hs) s d)
    {p : Nat} (hp : p ∈ K.refs g) :
    ∃ i a b c, p < 2 * gs.length ∧ i < (gs.map (Block.size ∘ emit)).sum ∧
      (compile K.refs emit (gs ++ g :: hs)).ports.out p = some i ∧
      s.out p = some a ∧ read A (compile K.refs emit (gs ++ g :: hs)).rows i = some b ∧
      d.out p = some c ∧ P a b c := by
  obtain ⟨u, pre, _⟩ := h.compiled.trace.initial
  have earlier := h.compiled.trace.equation.1 p hp
  have used : p ∈ s.used := by
    rw [h.compiled.trace.used, List.flatMap_append, List.flatMap_cons]
    exact List.mem_append_right _ (List.mem_append_left _ hp)
  obtain ⟨a, ha⟩ := h.compiled.trace.valid.usedOut p used
  obtain ⟨i, b, c, hi, _, hb, hc, _, pr⟩ := h.all_ports p a ha
  refine ⟨i, a, b, c, earlier, ?_, hi, ha, hb, hc, pr⟩
  rw [(compile_prefix K.refs emit gs (g :: hs)).2 p earlier] at hi
  rw [← compile_rows K.refs emit gs]
  exact ((h.template.realize A pre).port p).bound i hi

/-- Sharing inside a numerical block never identifies two different live
inputs of the corresponding source gate. Aliases in the archive are harmless. -/
theorem Certified.separate_inputs (h : Certified K emit A P T (gs ++ g :: hs) s d)
    {p q i : Nat} (hp : p ∈ K.refs g) (hq : q ∈ K.refs g)
    (pi : (compile K.refs emit (gs ++ g :: hs)).ports.out p = some i)
    (qi : (compile K.refs emit (gs ++ g :: hs)).ports.out q = some i) : p = q := by
  obtain ⟨u, z, pre, e, _, _, _⟩ := h.compiled.trace.record
  have earlier := h.compiled.trace.equation.1
  have same := (compile_prefix K.refs emit gs (g :: hs)).2
  rw [same p (earlier p hp)] at pi
  rw [same q (earlier q hq)] at qi
  obtain ⟨_, own, _, used⟩ := h.template.wiring pre
  apply own p q i _ _ pi qi
  · rw [used]; exact (e.live p hp).2
  · rw [used]; exact (e.live q hq).2

#print axioms Certified.equation
#print axioms Certified.input
#print axioms Certified.separate_inputs

end CCV.Lift
