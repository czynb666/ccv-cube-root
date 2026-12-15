import CCV.MixedOut.Archive
import CCV.MixedOut.Compare
import CCV.MixedOut.Emit
import CCV.MixedOut.Checks
import CCV.MixedOut.Decode

namespace CCV.MixedOut

open MixedSchedule Sharing
open Encoding.Extra.Mixed (Data)
open MixedSchedule.Route (PanelWires TapeWires Routed)

variable {m P a n p z d : Nat} {v : Trace} {ρ : Env} {panel : RowLayout.Grid} {src : Bus}
    {b : Data m P (a+1)} {f : Tape P (a+1)} {out : Route.Outlets}

def portB (P a : Nat) (panel : RowLayout.Grid) (out : Route.Outlets) (p : Nat) : Build (Ports (a+1)) :=
  seqB (checksB emit P (Route.addr out p)) (decodeB (panel p 0) (panel p 1))

def tailN (P n : Nat) := 2*P * (checksN P n + rowN n)
def tailD (P n : Nat) := checksD P n + rowD n

/-- Use this fragment when the arithmetic words have already been routed. -/
def tailB (P a : Nat) (panel : RowLayout.Grid) (out : Route.Outlets) : Build (Archive (a+1)) :=
  seqB (parB (2*P) (checksN P (a+1) + rowN (a+1)) (portB P a panel out)) fun r =>
    pureB ⟨panel (4*P+2) 0,r⟩

def outputB (P a : Nat) (panel : RowLayout.Grid) (src : Bus) : Build (Archive (a+1)) :=
  seqB (Route.allB P (a+1) panel src) (tailB P a panel)

theorem port_size (P a : Nat) (panel : RowLayout.Grid) (out : Route.Outlets) (p z : Nat) :
    (portB P a panel out p z).size = checksN P (a+1) + rowN (a+1) := by
  simp only [portB, seqB, checks_size emit_size, decode_size]

theorem tail_size (P a : Nat) (panel : RowLayout.Grid) (out : Route.Outlets) (z : Nat) :
    (tailB P a panel out z).size = tailN P (a+1) := by
  simp only [tailB, seqB, parB, pureB, Nat.add_zero, tailN]

private theorem seq_size {α β : Type} (x : Build α) (y : α → Build β) (z : Nat) :
    (seqB x y z).size = (x z).size + (y (x z).out (z+(x z).size)).size := rfl

theorem output_size (P a : Nat) (panel : RowLayout.Grid) (src : Bus) (z : Nat) :
    (outputB P a panel src z).size = totalN P (a+1) := by
  rw [outputB, seq_size, tail_size, totalN, Route.allB, Route.total, tailN, parB]

theorem port_spec (hy : PanelWires v ρ z d b panel) (hr : Routed v ρ z d b f out) (hp : p < 2*P) :
    Spec v z (portB P a panel out p) (checksN P (a+1) + rowN (a+1))
      (PortWires v ρ (z+(checksN P (a+1) + rowN (a+1))) (d+tailD P (a+1)) (atTape b f p)) := by
  have hu : RowWires v ρ z d (Route.cell b f p) (Route.addr out p) := hr p hp
  rw [portB, tailD, ← Nat.add_assoc z, ← Nat.add_assoc d]
  refine Spec.seq (checks_spec (compare_spec emit_spec) hu) ?_
  intro r ht
  have hc := hy.mono (Nat.le_add_right z (checksN P (a+1))) (Nat.le_add_right d (checksD P (a+1)))
  have hk := hc p (by unfold MixedInput.bands; omega)
  rw [atTape, MixedInput.readKind, ite_eq_left hp]
  exact decode_spec (hk 0 (by unfold MixedInput.pitch; omega))
    (hk 1 (by unfold MixedInput.pitch; omega)) ht

private theorem flag_wire {b : Data m P n} (hy : PanelWires v ρ z d b panel) :
    Bit v ρ z d (panel (4*P+2) 0) (.lit (MixedInput.ok b)) :=
  hy _ (by unfold MixedInput.bands; omega) _ (by unfold MixedInput.pitch; omega)

theorem tail_spec (hy : PanelWires v ρ z d b panel) (hr : Routed v ρ z d b f out) :
    Spec v z (tailB P a panel out) (tailN P (a+1))
      (ArchiveWires v ρ (z+tailN P (a+1)) (d+tailD P (a+1)) P (MixedInput.ok b) (atTape b f)) := by
  let Q (p : Nat) := PortWires v ρ (z+tailN P (a+1)) (d+tailD P (a+1)) (atTape b f p)
  refine Spec.seq (m := 0) (Spec.par Q ?_) ?_
  · intro p hp
    let c := checksN P (a+1) + rowN (a+1)
    have l := Nat.le_add_right z (p*c)
    have hr' : Routed v ρ (z+p*c) d b f out := fun j hj i => (hr j hj i).mono l (Nat.le_refl _)
    refine (port_spec (hy.mono l (Nat.le_refl _)) hr' hp).map ?_
    intro _ h
    apply h.mono _ (Nat.le_refl _)
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right c hp) _
  · exact fun _ h => Spec.pure ⟨(flag_wire hy).mono (Nat.le_add_right ..) (Nat.le_add_right ..),h⟩

/-- No tape wire, even a padded one, is required with zero records. -/
theorem empty_spec {b : Data m 0 (a+1)} (hy : PanelWires v ρ z d b panel) (src : Bus)
    (y : Nat → Option (Model.Val (a+1))) :
    Spec v z (outputB 0 a panel src) 0 (ArchiveWires v ρ z d 0 (MixedInput.ok b) y) := by
  intro _
  have e : (outputB 0 a panel src z).size = 0 := by simp [output_size, totalN, Route.total]
  refine ⟨e,?_,flag_wire hy,fun _ hp => False.elim (Nat.not_lt_zero _ hp)⟩
  intro i hi
  rw [e] at hi
  exact False.elim (Nat.not_lt_zero _ hi)

theorem output_spec (hy : PanelWires v ρ z d b panel) (hf : TapeWires v ρ z d f src) :
    Spec v z (outputB P a panel src) (totalN P (a+1))
      (ArchiveWires v ρ (z+totalN P (a+1)) (d+totalD P (a+1)) P (MixedInput.ok b) (atTape b f)) := by
  by_cases hp : P = 0
  · subst P
    rw [show totalN 0 (a+1) = 0 by simp [totalN, Route.total], show totalD 0 (a+1) = 0 from rfl]
    exact empty_spec hy src _
  rw [outputB, totalN, totalD, ite_eq_right hp, ← Nat.add_assoc z, ← Nat.add_assoc d,
    ← Nat.add_assoc d]
  refine Spec.seq (Route.all_spec hy hf) ?_
  intro r hr
  exact tail_spec (hy.mono (Nat.le_add_right ..) (by omega)) hr

theorem terminal_spec (hn : 3 ≤ a+1) (t : Tick P (a+1)) (hy : PanelWires v ρ z d b panel)
    (hf : TapeWires v ρ z d (frame hn t b (stages P)) src) :
    Spec v z (outputB P a panel src) (totalN P (a+1))
      (ArchiveWires v ρ (z+totalN P (a+1)) (d+totalD P (a+1)) P (MixedInput.ok b) (terminal hn t b)) :=
  output_spec hy hf

theorem execute_spec {t : Tick P (a+1)} (hn : 3 ≤ a+1) (ht : CorrectTick hn t)
    (hy : PanelWires v ρ z d b panel) (hf : TapeWires v ρ z d f src)
    (he : MixedInput.ok b = true → f = frame hn t b (stages P)) :
    Spec v z (outputB P a panel src) (totalN P (a+1))
      (Reports v ρ (z+totalN P (a+1)) (d+totalD P (a+1)) b) :=
  (output_spec hy hf).map fun _ => atTape_reports hn ht he

#print axioms port_size
#print axioms output_size
#print axioms port_spec
#print axioms tail_spec
#print axioms empty_spec
#print axioms output_spec
#print axioms terminal_spec
#print axioms execute_spec

end CCV.MixedOut
