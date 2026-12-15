import CCV.MixedKernel.Physical
import CCV.MixedKernel.Checks

namespace CCV.MixedKernel
open CCV.Sharing CCV.MixedCoefficients CCV.MixedSeries
open CCV.MixedSchedule (Tape AtStage pad)
open CCV.MixedBridge (precision)
open CCV.Slots.Mix (Node)
open CCV.MixedTensor (kernel basis coord)

variable {k : Nat}

/-- Semantic check independent of the unreduced encoding: the observed
    fractions represent the two rational kernels in the inverse equation. -/
structure Values (C : Replay.Dag) (xs : List Bool) (B : Nat) (o : Table k)
    (x : Spin.Mat (k+1)) : Prop where
  A : ∀ h, h < k+1 → ∀ c, Represents (observe C xs B (o.linear h c))
    (coord (kernel x (basis k h) (Spin.inv x)) c)
  Q : ∀ h, h < k+1 → ∀ w, w < k+1 → ∀ c, Represents (observe C xs B (o.quad h w c))
    (coord (kernel x (basis k h) (basis k w)) c)

theorem TableAt.values {C : Replay.Dag} {xs : List Bool} {ρ : Env} {d B b : Nat}
    {o : Table k} {p : FMat (k+1)} {x : Spin.Mat (k+1)}
    (ht : TableAt (dagTrace C xs) ρ C.size d B o p) (hp : MGood b p x) : Values C xs B o x := by
  constructor
  · intro h hh c
    rw [Table.linear, (read_entry ((ht.A h hh).coord ht.zero c)).2.2]
    exact ((hp.kernel (good_basis k h) hp.inv).coord c).rep
  · intro h hh w hw c
    rw [Table.quad, (read_entry ((ht.Q h hh w hw).coord ht.zero c)).2.2]
    exact ((hp.kernel (good_basis k h) (good_basis k w)).coord c).rep

/-- One fixed, bounded fan-in graph for each shape. All old parents, stages,
    output orders and inverse rows use exactly the same gates and output pins. -/
theorem inverse_dag : ∃ e c, ∀ P k L, P ≤ L → k+1 ≤ L →
    let G := layered P k
    let o := layeredOut P k
    G.inputs = (k+1)*MixedSchedule.width P (k+1) ∧ G.size ≤ (L+2)^e ∧
    (∀ r, r < G.size → G.depth r ≤ c * Replay.sizeBits L ^ 3) ∧
    ∀ {hn : 3 ≤ k+1} {j i a : Nat} {rs : List (Node (k+1))} {f : Tape P (k+1)},
      rs.length ≤ pad P → AtStage hn P j rs (MixedSchedule.load f) →
      rs[i]? = some (.un .inv a) →
      let xs := oldBits f a
      xs.length = G.inputs ∧
      InverseAt (dagTrace G xs) (inputEnv xs) G.size (stageD P k) j i a rs f o ∧
      Values G xs (precision P k) o (Spin.Coordinates.decode (MixedSchedule.load f a)) := by
  obtain ⟨e,c,h⟩ := layered_budget
  refine ⟨e,c,?_⟩
  intro P k L hP hk G o
  obtain ⟨hi,hs,hd⟩ := h P k L hP hk
  refine ⟨hi,hs,hd,?_⟩
  intro hn j i a rs f hp ht hr xs
  have hi' := (List.getElem?_eq_some_iff.mp hr).1
  have ha := Nat.lt_trans (ht.topo i _ hr a (by simp [Lift.Row.refs])) hi'
  have hrow := MixedBridge.row_stored f (Nat.lt_of_lt_of_le ha hp)
  exact ⟨(oldBits_length f a).trans hi.symm, layered_inverse hp ht hr,
    (layered_correct hp ht ha).values (good_load hrow)⟩

#print axioms fdot_spec
#print axioms mdet_spec
#print axioms minv_spec
#print axioms mjordan_spec
#print axioms mlinv_spec
#print axioms mkernel_spec
#print axioms grid_spec
#print axioms terms_spec
#print axioms row_spec
#print axioms TableAt.row
#print axioms inverse_spec
#print axioms physical_inverse
#print axioms inverse_then
#print axioms stage_budget
#print axioms inverse_build
#print axioms TableAt.values
#print axioms inverse_dag
#print axioms Checks.signed_outputs

end CCV.MixedKernel
