import CCV.MixedKernel.Cost

namespace CCV.MixedKernel
open CCV.Sharing CCV.MixedSchedule
open CCV.MixedBridge (precision integer_correct realTape)
open CCV.MixedCoefficients (FMat)
open CCV.Slots.Mix (Node)

variable {P k m j i a s d B : Nat} {hn : 3 ≤ k+1} {b : Encoding.Extra.Mixed.Data m P (k+1)}
  {v : Trace} {ρ : Env} {src : Bus}

theorem TableAt.mono {o : Table k} {p : FMat (k+1)} {s' d' : Nat}
    (h : TableAt v ρ s d B o p) (hs : s ≤ s') (hd : d ≤ d') : TableAt v ρ s' d' B o p :=
  ⟨h.zero.mono hs hd, fun i hi => advance (h.A i hi) hs hd,
    fun i hi w hw => advance (h.Q i hi w hw) hs hd⟩

theorem physical_inverse (ha : MixedInput.ok b = true) (hj : j < stages P)
    (hr : (MixedInput.assembled b)[i]? = some (.un .inv a))
    (hf : Route.TapeWires v ρ s d (realTape hn b j) src) :
    Spec v s (tapeB P k a src) (stageN P k) (fun o =>
      InverseAt v ρ (s+stageN P k) (d+stageD P k) j i a (MixedInput.assembled b) (realTape hn b j) o) :=
  inverse_spec (row_capacity ha) (old_stage hn (integer_correct hn P) ha (Nat.le_of_lt hj)) hr hf

/-- A continuation can consume all the fraction wires without a copy
    layer. It receives the table itself, not only equal rational values. -/
theorem inverse_then {α : Type} {next : Table k → Build α} {N : Nat} {Q : α → Prop}
    (ha : MixedInput.ok b = true) (hj : j < stages P)
    (hr : (MixedInput.assembled b)[i]? = some (.un .inv a))
    (hf : Route.TapeWires v ρ s d (realTape hn b j) src)
    (hnext : ∀ o, InverseAt v ρ (s+stageN P k) (d+stageD P k) j i a
      (MixedInput.assembled b) (realTape hn b j) o → Spec v (s+stageN P k) (next o) N Q) :
    Spec v s (seqB (tapeB P k a src) next) (stageN P k + N) Q :=
  Spec.seq (physical_inverse ha hj hr hf) hnext

/-- The program and allocation are fixed before the trace, stage, record
    list or tape is supplied. `u` denotes the k+1 incoming word buses. -/
theorem inverse_build : ∃ e c, ∀ P k L, P ≤ L → k+1 ≤ L → ∀ s (u : Nat → Bus),
    (stageB P k u s).size = stageN P k ∧ stageN P k ≤ (L+2)^e ∧
    ∀ {hn : 3 ≤ k+1} {v : Trace} {ρ : Env} {d j a : Nat} {rs : List (Node (k+1))} {f : Tape P (k+1)},
      rs.length ≤ pad P → AtStage hn P j rs (load f) → a < rs.length →
      WordsAt v ρ s d (width P (k+1)) u (MixedBridge.rowWords f a) →
      Spec v s (stageB P k u) (stageN P k) (fun o => TableAt v ρ (s+stageN P k)
        (d+c*Replay.sizeBits L^3) (precision P k) o (parent f a)) := by
  obtain ⟨e,c,h⟩ := stage_budget
  refine ⟨e,c,?_⟩
  intro P k L hP hk s u
  obtain ⟨hg,hd⟩ := h P k L hP hk
  refine ⟨stage_size .., hg, ?_⟩
  intro hn v ρ d j a rs f hp hs ha hu
  exact (stage_spec hp hs ha hu).map fun _ ho => ho.mono (Nat.le_refl _) (Nat.add_le_add_left hd d)

#print axioms physical_inverse
#print axioms inverse_then
#print axioms inverse_build

end CCV.MixedKernel
