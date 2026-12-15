import CCV.MixedInvRoute.Checks

namespace CCV.MixedInvRoute
open Sharing MixedSchedule
open MixedClear (Entry)
open MixedBridge (precision realTape)
open MixedInput (inputs ok accepted)
open MixedOut.Standalone (arity pins)
open Encoding.Extra.Mixed (Data)
open Replay (sizeBits)

/-- The local compiler is fixed before the data, the stage and its trace.
    Its only run-time inputs are the three indicated groups of wires. -/
theorem route_build : ∃ e c, ∀ m P k,
    let L := inputs m P (k+1)
    ∀ (s t i l : Nat) (q : Col) (raw : Bus) (panel : RowLayout.Grid) (src : Bus),
      let run := routeB m P k t i l q raw panel src
      (run s).size = routeN m P k ∧ (run s).size ≤ (L+2)^e ∧ (run s).out = routeOut m P k s ∧
      ∀ {b : Data m P (k+1)} (ha : ok b = true) {j d : Nat} {v : Trace}, j ≤ stages P →
        let hn := (accepted ha).2.1
        Rep v b.env s d L raw Words.Expr.var → Route.PanelWires v b.env s d b panel →
        Route.TapeWires v b.env s d (realTape hn b j) src →
        Spec v s run (routeN m P k) (fun o => Entry v b.env (s+routeN m P k)
          (d+c*sizeBits L^4) (precision P k) o (target hn b j t i l q)) := by
  obtain ⟨e,c,h⟩ := route_budget
  refine ⟨e,c,?_⟩
  intro m P k L s t i l q raw panel src run
  obtain ⟨hN,hD⟩ := h m P k
  have hs : (run s).size = routeN m P k := route_size ..
  refine ⟨hs,Nat.le_trans (Nat.le_of_eq hs) hN,route_out ..,?_⟩
  intro b ha j d v hj hn hr hp hf
  exact (route_spec hn ha hj hr hp hf t i l q).map fun _ ho =>
    ho.mono (Nat.le_refl _) (Nat.add_le_add_left hD d)

/-- Standalone, fully layered circuit. In this version the panel is internal.
    The polynomial also accounts for every copy of an unused gate. -/
theorem inverse_dag : ∃ e c, ∀ m P k,
    let L := inputs m P (k+1)
    let G := layered m P k
    G.inputs = arity m P (k+1) ∧ G.size ≤ (L+2)^e ∧
    (∀ x, x < G.size → G.depth x ≤ c * sizeBits L ^ 4) ∧
    ∀ {b : Data m P (k+1)} (ha : ok b = true) {j : Nat}, j ≤ stages P →
      let hn := (accepted ha).2.1
      let xs := pins b (realTape hn b j)
      xs.length = G.inputs ∧
      ∀ {t i l : Nat}, t < degree P (k+1) → i < pad P → l < k+1 →
        ∀ q : Col, q.InRange (variables P (k+1)) →
          MixedKernel.observe G xs (precision P k)
            (q.get (outlets m P k) (MixedTensor.start (pad P) k t i + l)) = target hn b j t i l q := by
  obtain ⟨e,c,h⟩ := layered_budget
  refine ⟨e,c,?_⟩
  intro m P k L G
  obtain ⟨hi,hs,hd⟩ := h m P k
  refine ⟨hi,hs,hd,?_⟩
  intro b ha j hj hn xs
  refine ⟨(MixedOut.Standalone.pins_length b (realTape hn b j)).trans hi.symm,?_⟩
  exact fun ht hi hc q hq => layered_column hn ha hj ht hi hc q hq

#print axioms Col.miss
#print axioms Col.port_spec
#print axioms safe_spec
#print axioms safe_positive
#print axioms select_entry_spec
#print axioms flag_spec
#print axioms kernel_spec
#print axioms route_size
#print axioms route_out
#print axioms route_spec
#print axioms route_cubic
#print axioms route_budget
#print axioms route_build
#print axioms invSystem_inv
#print axioms invSystem_other
#print axioms invSystem_Q
#print axioms flat_spec
#print axioms inv_spec
#print axioms inv_budget
#print axioms graph_spec
#print axioms layered_spec
#print axioms layered_budget
#print axioms layered_values
#print axioms inverse_dag
#print axioms Checks.hits
#print axioms Checks.misses

end CCV.MixedInvRoute
