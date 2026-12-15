import CCV.MixedUniform

namespace CCV.MixedUniform
open FullGraph FullGraph.Packet
open MixedRoots (Root)
open Encoding.Extra.Mixed (Data execute Reads execute_iff)

variable {m P k e c d : Nat} (hn : 3 ≤ k+1) (hb : Budget e c) (hd : Depth c d)

private theorem none_iff {a b : Nat} (h : a = b) (f v : Bool) :
    (if a = b ∧ some f = some true then some v else none) = none ↔ f = false := by
  cases f <;> simp [h]

theorem answer_none (b : Data m P (k+1)) (q : Root P (k+1)) :
    answer hn hb hd m q (List.ofFn b.bits) = none ↔ execute b = none := by
  have h : (List.ofFn b.bits).length = MixedInput.inputs m P (k+1) := List.length_ofFn
  rw [answer,RunsAt.bit_eq,RunsAt.bit_eq,none_iff h,Root.locate,rejects hn hb hd]

private theorem option_iff {α : Type} (a : Option Bool) (x : Option α) (f : α → Prop)
    (hn : a = none ↔ x = none) (ht : a = some true ↔ ∃ y, x = some y ∧ f y) (t : Bool) :
    a = some t ↔ ∃ y, x = some y ∧ (t = true ↔ f y) := by
  cases x with
  | none => simp [hn.mpr rfl]
  | some y =>
    cases a with
    | none => exact False.elim (by cases hn.mp rfl)
    | some u =>
      simp only [Option.some.injEq,exists_eq_left'] at ht ⊢
      rw [← ht]
      cases u <;> cases t <;> decide

theorem answer_data (b : Data m P (k+1)) (q : Root P (k+1)) (t : Bool) :
    answer hn hb hd m q (List.ofFn b.bits) = some t ↔
      ∃ y, execute b = some y ∧ (t = true ↔ q.Matches y) :=
  option_iff _ _ (fun y => q.Matches y) (answer_none hn hb hd b q) (answer_iff hn hb hd b q) t

theorem wrong_length (q : Root P (k+1)) {xs : List Bool} (hx : xs.length ≠ MixedInput.inputs m P (k+1)) :
    answer hn hb hd m q xs = none := by rw [answer,ite_eq_right (fun h => hx h.1)]

/-- No correctness promise on the raw string. Rejection is not an answer
    of `false`, and a request for an absent port is an ordinary value query. -/
theorem answer_list (m : Nat) (q : Root P (k+1)) (xs : List Bool) (t : Bool) :
    answer hn hb hd m q xs = some t ↔ ∃ b : Data m P (k+1), ∃ ds s,
      xs = List.ofFn b.bits ∧ Reads b ds ∧ Model.run b.input (List.ofFn ds) = some s ∧
        (t = true ↔ q.Matches s) := by
  constructor
  · intro h
    cases he : Encoding.Extra.Tape.fromList m (Encoding.Extra.Mixed.size m P (k+1)) (((k+1)+5)*P) xs with
    | none =>
      rw [wrong_length hn hb hd q (m := m) (Encoding.Extra.Tape.fromList_none.mp he)] at h
      contradiction
    | some b =>
      obtain rfl := Encoding.Extra.Tape.fromList_iff.mp he
      obtain ⟨s,hs,hu⟩ := (answer_data hn hb hd b q t).mp h
      obtain ⟨ds,hr,_,hv⟩ := execute_iff.mp hs
      exact ⟨b,ds,s,rfl,hr,hv,hu⟩
  · rintro ⟨b,ds,s,rfl,hr,hv,hu⟩
    exact (answer_data hn hb hd b q t).mpr ⟨s,execute_iff.mpr ⟨ds,hr,hn,hv⟩,hu⟩

#print axioms answer_none
#print axioms answer_data
#print axioms wrong_length
#print axioms answer_list

end CCV.MixedUniform
