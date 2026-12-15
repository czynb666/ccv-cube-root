import CCV.MixedGraph.Raw

namespace CCV.MixedGraph
open Sharing MixedOut
open Encoding.Extra.Mixed (Data execute)
open MixedInput (inputs ok)

variable {m P k i : Nat} (hn : 3 ≤ k+1)

include hn in
/-- Padding is a legal witness at every shape, even with no assignment.
    It is used only to establish data-independent physical pin bounds. -/
theorem padding (m P : Nat) : ∃ b : Data m P (k+1), ok b = true := by
  let ds : Encoding.Extra.Mixed.Rows P (k+1) := fun _ => .pad
  have hw : Model.WellTyped (List.ofFn ds) := by
    apply (Encoding.Extra.Mixed.wellTyped_rows ds).mpr
    simp [ds,Model.Gate.paramsOK,Encoding.Extra.Mixed.LinearRows,Encoding.Extra.Mixed.SlotKinds,
      Model.Gate.refs,Model.Gate.inputsOK]
  obtain ⟨b,hb⟩ := (Encoding.Extra.Mixed.capacity_iff m ds).mpr ⟨fun _ => trivial,hn,hw⟩
  exact ⟨b,(MixedInput.flag_iff b).mpr ⟨ds,hb⟩⟩

def Within {N : Nat} (C : Replay.Dag) (h P : Nat) (r : Archive N) : Prop :=
  (r.flag < C.size ∧ C.depth r.flag ≤ h) ∧ ∀ i, i < 2*P →
    (∀ t, (r.row i).kind t < C.size ∧ C.depth ((r.row i).kind t) ≤ h) ∧
    ∀ x, (r.row i).value x < C.size ∧ C.depth ((r.row i).value x) ≤ h

theorem reports_bound {C : Replay.Dag} {xs : List Bool} {h : Nat} {ρ : Env}
    {b : Data m P (k+1)} {r : Archive (k+1)}
    (hr : Reports (dagTrace C xs) ρ C.size h b r) : Within C h P r := by
  obtain ⟨_,h,_⟩ := hr
  exact ⟨⟨h.flag.lt,h.flag.depth⟩, fun i hi =>
    ⟨fun t => ⟨((h.port i hi).kind t).lt,((h.port i hi).kind t).depth⟩,
     fun x => ⟨((h.port i hi).value x).lt,((h.port i hi).value x).depth⟩⟩⟩

theorem output_bounds (m P : Nat) :
    Within (graph hn m P) (limit m P k) P (outputs hn m P) := by
  obtain ⟨_,hb⟩ := padding hn m P
  exact reports_bound (graph_spec hn hb).2.2

def rewire {N : Nat} (r : Archive N) (f : Nat → Nat) : Archive N :=
  ⟨f r.flag,fun i => ⟨f ∘ (r.row i).kind,f ∘ (r.row i).value⟩⟩

def net (m P : Nat) := BooleanGraph.bounded (graph hn m P) (limit m P k)
def pins (m P : Nat) := rewire (outputs hn m P) (BooleanGraph.pin (graph hn m P) (limit m P k))

private theorem carry {h i : Nat} {C : Replay.Dag} (hi : i < C.size ∧ C.depth i ≤ h) :
    BooleanGraph.pin C h i < (BooleanGraph.bounded C h).size ∧
      (BooleanGraph.bounded C h).depth (BooleanGraph.pin C h i) ≤ h := by
  have hp := (BooleanGraph.pin_spec C hi.1 hi.2).1
  exact ⟨hp,BooleanGraph.bounded_depth C hp⟩

theorem pin_bounds (m P : Nat) : Within (net hn m P) (limit m P k) P (pins hn m P) := by
  have h := output_bounds hn m P
  exact ⟨carry h.1,fun i hi => ⟨fun t => carry ((h.2 i hi).1 t),fun x => carry ((h.2 i hi).2 x)⟩⟩

private theorem read_congr {N : Nat} {r q : Archive N} {v w : Env}
    (hf : v r.flag = w q.flag)
    (hp : ∀ i, i < 2*P → ∀ x, v ((r.row i).value x) = w ((q.row i).value x)) :
    r.result P v = q.result P w := by
  have e : r.read P v = q.read P w := by
    funext i
    rw [Archive.read,Archive.read]
    split
    next hi =>
      have he := funext (hp i hi)
      rw [Ports.read,Ports.read,he]
    next => rfl
  rw [Archive.result,Archive.result,hf,e]

theorem simulation (m P : Nat) (xs : List Bool) :
    (pins hn m P).result P ((net hn m P).eval xs) =
      (outputs hn m P).result P ((graph hn m P).eval xs) := by
  have h := output_bounds hn m P
  apply read_congr
  · exact (BooleanGraph.pin_spec _ h.1.1 h.1.2).2 xs
  · intro i hi x
    have hv := (h.2 i hi).2 x
    exact (BooleanGraph.pin_spec _ hv.1 hv.2).2 xs

private theorem raw_bit {C : Replay.Dag} {xs : List Bool} {h : Nat} {ρ : Env}
    {b : Data m P (k+1)} {r : Archive (k+1)}
    (hf : C.eval xs r.flag = ok b) (hr : ok b = true → Reports (dagTrace C xs) ρ C.size h b r)
    (hi : i < 2*P) (x : Option (Model.Val (k+1))) :
    (C.eval xs r.flag && C.eval xs ((r.row i).value x)) = true ↔
      ∃ s, execute b = some s ∧ s.out i = x := by
  cases ha : ok b with
  | true => exact (hr ha).value_iff hi x
  | false => rw [hf,ha,(MixedInput.flag_reject b).mp ha]; simp

theorem value_bit (b : Data m P (k+1)) (hi : i < 2*P) (x : Option (Model.Val (k+1))) :
    let v := (net hn m P).eval (List.ofFn b.bits)
    let r := pins hn m P
    (v r.flag && v ((r.row i).value x)) = true ↔
      ∃ s, execute b = some s ∧ s.out i = x := by
  let xs := List.ofFn b.bits
  have h := output_bounds hn m P
  have hv := (h.2 i hi).2 x
  have ef : (net hn m P).eval xs (pins hn m P).flag =
      (graph hn m P).eval xs (outputs hn m P).flag := (BooleanGraph.pin_spec _ h.1.1 h.1.2).2 xs
  have ex : (net hn m P).eval xs (((pins hn m P).row i).value x) =
      (graph hn m P).eval xs (((outputs hn m P).row i).value x) := (BooleanGraph.pin_spec _ hv.1 hv.2).2 xs
  dsimp only
  unfold xs at ef ex
  rw [ef,ex]
  exact raw_bit (h := limit m P k) (ρ := b.env) (r := outputs hn m P)
    (flag_eq hn b) (fun ha => (graph_spec hn ha).2.2) hi x

def solve (m P : Nat) (xs : List Bool) : Option (MixedInput.Answer (k+1)) :=
  if xs.length = inputs m P (k+1) then (pins hn m P).result P ((net hn m P).eval xs) else none

theorem solve_eq (m P : Nat) (xs : List Bool) :
    solve hn m P xs = MixedInput.evaluate m P (k+1) xs := by
  rw [solve, MixedInput.evaluate]
  cases he : Encoding.Extra.Tape.fromList m (Encoding.Extra.Mixed.size m P (k+1)) (((k+1)+5)*P) xs with
  | none =>
    have h : xs.length ≠ inputs m P (k+1) := Encoding.Extra.Tape.fromList_none.mp he
    rw [ite_eq_right h]; rfl
  | some b =>
    obtain rfl := Encoding.Extra.Tape.fromList_iff.mp he
    rw [ite_eq_left (show (List.ofFn b.bits).length = inputs m P (k+1) from List.length_ofFn),
      Option.bind_some, MixedInput.answers_eq,simulation,raw_result]

theorem solve_iff (m P : Nat) (xs : List Bool) (y : MixedInput.Answer (k+1)) :
    solve hn m P xs = some y ↔ ∃ b : Data m P (k+1), ∃ ds s,
      xs = List.ofFn b.bits ∧ Encoding.Extra.Mixed.Reads b ds ∧ 3 ≤ k+1 ∧
      Model.run b.input (List.ofFn ds) = some s ∧ s.out = y := by
  rw [solve_eq,MixedInput.evaluate_iff]

#print axioms output_bounds
#print axioms pin_bounds
#print axioms simulation
#print axioms value_bit
#print axioms solve_eq
#print axioms solve_iff

end CCV.MixedGraph
