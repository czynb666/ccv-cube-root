import CCV.SeriesDag.Encoded

namespace CCV.SeriesDag.Encoded
open Sharing Model RowLayout

/-- The all-padding description witnesses the wiring invariants for every
    shape, including zero address bits and an empty archive. -/
private theorem pads (w n m cap : Nat) :
    ∃ (desc ext : List Bool) (gs : List BGate) (s : Store Bool), ext.length = m ∧
      Encoding.decodeBits w n desc = some gs ∧ Encoding.Inputs ext.length gs ∧
      bRun (Encoding.codeInput ext) gs = some s ∧ gs.countP BGate.isCmp ≤ cap := by
  let gs := List.replicate n BGate.pad
  let ext := List.replicate m false
  have all (g : BGate) (hg : g ∈ gs) : g = .pad := (List.mem_replicate.mp hg).2
  have indexed (i : Nat) (g : BGate) (he : gs[i]? = some g) : g = .pad := by
    obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp he
    rw [← e]
    exact all _ (List.getElem_mem hi)
  have fit : Encoding.Fits w gs := by
    intro g hg
    rw [all g hg]
    exact ⟨Nat.two_pow_pos w,Nat.two_pow_pos w⟩
  have ok : Encoding.Legal gs := by
    constructor
    · intro i g e
      rw [indexed i g e]
      simp [BGate.refs]
    · intro i k g h e _ _
      rw [indexed i g e]
      simp [BGate.refs]
  obtain ⟨desc,hd⟩ := Encoding.encodeBits_exists_iff.mpr fit
  obtain ⟨s,hr⟩ := (Encoding.bRun_iff_legal (Encoding.codeInput ext) gs).mpr ok
  refine ⟨desc,ext,gs,s,List.length_replicate,Encoding.decodeBits_eq_some_iff.mpr
    ⟨List.length_replicate,hd⟩,?_,hr,?_⟩
  · intro i j e
    cases indexed i (.input j) e
  · have hc : (List.replicate n BGate.pad).countP BGate.isCmp = 0 := by
      clear gs ext all indexed fit ok hd hr
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, BGate.isCmp, ih]
    exact Nat.le_trans (Nat.le_of_eq hc) (Nat.zero_le _)

theorem graph_built (w n m cap : Nat) :
    Mantissa.Built (circuit w n m cap) (suffixB w n m cap) (finishN n (min n cap)) ∧
      DivBus (graph w n m cap) (2*n) (depthBound w n m cap) (values w n m cap) := by
  obtain ⟨_,ext,_,_,rfl,hd,hx,hr,hc⟩ := pads w n m cap
  have h := compiled hd hx hr hc
  exact ⟨h.1,h.2.1⟩

private theorem built_size {C : Replay.Dag} {a : Build Bus} {N L : Nat}
    (h : Mantissa.Built C a N) (he : C.inputs = L) :
    (compile C a).inputs = L ∧ (compile C a).size = C.size + N := ⟨he,h.size⟩

theorem graph_size (w n m cap : Nat) :
    (graph w n m cap).inputs = inputs w n m ∧
    (graph w n m cap).size = (circuit w n m cap).size + finishN n (min n cap) :=
  built_size (graph_built w n m cap).1 (size_exact w n m cap).1

private theorem old_visible {w n m cap i : Nat} (hi : i < (circuit w n m cap).size)
    (hd : (circuit w n m cap).depth i ≤ latency w n m) :
    i < (graph w n m cap).size ∧ (graph w n m cap).depth i ≤ depthBound w n m cap := by
  refine ⟨Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _),?_⟩
  rw [graph,compile,extend_depth_old _ _ hi]
  exact Nat.le_trans hd (Nat.le_add_right _ _)

theorem graph_outputs (w n m cap : Nat) :
    let C := graph w n m cap
    let d := depthBound w n m cap
    (flag w n m < C.size ∧ C.depth (flag w n m) ≤ d) ∧
      DivBus C (2*n) d (present w n m) ∧ DivBus C (2*n) d (values w n m cap) := by
  have hf := terminal_safe w m cap (n := n) (i := 11*n+2*n) (j := 0) (by unfold bands; omega)
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (pitch_bounds n).1)
  refine ⟨old_visible hf.1 hf.2,?_,(graph_built w n m cap).2⟩
  intro p hp
  have t := port_bus w m cap hp 0 (by omega)
  exact old_visible t.1 t.2

#print axioms graph_built
#print axioms graph_size
#print axioms graph_outputs

end CCV.SeriesDag.Encoded
