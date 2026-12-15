import CCV.MixedOut.Checked
import CCV.MixedSchedule.Loop

namespace CCV.MixedOut

open MixedSchedule Sharing
open Encoding.Extra.Mixed (Data)
open MixedInput (ok records output assembled)
open Lift.Mixed (net)

variable {m P a p : Nat} {b : Data m P (a+1)} {f g : Tape P (a+1)}

/-- No equality, sign or zero-fill assumption on any padding word. -/
def SameRows (b : Data m P (a+1)) (f g : Tape P (a+1)) : Prop :=
  ∀ i : Fin (pad P), i.val < (assembled b).length → ∀ c j, f (pin i c j) = g (pin i c j)

theorem absent_cell (ha : ok b = true) (hp : p < 2*P)
    (he : (net b.input (List.ofFn (records b))).ports.out p = none) (f : Tape P (a+1)) :
    Route.cell b f p = fun _ => 0 := by
  obtain ⟨hr,_,hw⟩ := MixedInput.accepted ha
  funext c
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [show (0 : BitVec (width P (a+1))).getLsbD j = false by simp]
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨r,hidx,hsel,_⟩ := (Route.cell_at b f p c ⟨j,hj⟩).mp hit
  rw [(MixedInput.address_iff hr hw hp hidx).mp hsel] at he
  contradiction

theorem SameRows.cell (h : SameRows b f g) (ha : ok b = true) (hp : p < 2*P) :
    Route.cell b f p = Route.cell b g p := by
  cases he : (net b.input (List.ofFn (records b))).ports.out p with
  | none => rw [absent_cell ha hp he f, absent_cell ha hp he g]
  | some i =>
    obtain ⟨s,hs⟩ := accepted_run ha
    have hi := (MixedInput.port_info hs p).2 i he
    have hl := Lift.Mixed.row_bound b.input (List.ofFn (records b))
    rw [List.length_ofFn] at hl
    have hr := Nat.lt_of_lt_of_le hi hl
    have hrow : i < (assembled b).length := by
      obtain ⟨hd,_,hw⟩ := MixedInput.accepted ha
      rw [MixedInput.assembled_eq hd hw]; exact hi
    rw [Route.cell_eq ha hp hr he f, Route.cell_eq ha hp hr he g]
    funext c
    exact congrArg wordLE (funext (h ⟨i,Nat.lt_of_lt_of_le hr (Nat.le_max_right _ _)⟩ hrow c))

theorem SameRows.read (h : SameRows b f g) (ha : ok b = true) : atTape b f = atTape b g := by
  funext p
  by_cases hp : p < 2*P
  · rw [atTape, atTape, h.cell ha hp]
  · have hl := Nat.le_of_not_lt hp
    rw [atTape_outside _ _ hl, atTape_outside _ _ hl]

/-- A final coordinate interface independent of the implementation of
    any intermediate tick. Only the final real words have to match. -/
def target (hn : 3 ≤ a+1) (b : Data m P (a+1)) :=
  save P (trajectory hn P (assembled b) (stages P))

theorem real_rows_spec {v : Trace} {ρ : Env} {z d : Nat} {panel : RowLayout.Grid} {src : Bus}
    (hn : 3 ≤ a+1) (hy : Route.PanelWires v ρ z d b panel) (hf : Route.TapeWires v ρ z d f src)
    (h : ok b = true → SameRows b f (target hn b)) :
    Spec v z (checkedB P a panel src) (totalN P (a+1) + maskN P (a+1))
      (OutputWires v ρ (z+(totalN P (a+1) + maskN P (a+1))) (d+totalD P (a+1)+1) b) := by
  rw [checkedB, ← Nat.add_assoc z]
  refine Spec.seq (output_spec hy hf) ?_
  intro r hr
  apply mask_spec
  have ht := Loop.tick_ok hn P
  by_cases ha : ok b = true
  · rw [(h ha).read ha] at hr
    exact atTape_reports hn ht (fun h' => (frame_eq hn ht h' (Nat.le_refl _)).symm) hr
  · exact atTape_reports hn ht (fun h' => False.elim (ha h')) hr

#print axioms absent_cell
#print axioms SameRows.cell
#print axioms SameRows.read
#print axioms real_rows_spec

end CCV.MixedOut
