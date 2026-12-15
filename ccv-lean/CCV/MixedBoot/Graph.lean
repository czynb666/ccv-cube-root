import CCV.MixedBoot.Bank
import CCV.MixedBoot.Address
import CCV.MixedBoot.Cost
import CCV.BooleanGraph
import CCV.MixedSchedule.Driver

namespace CCV.MixedBoot

open Sharing Words MixedSchedule
open MixedSchedule.Route (TapeWires)
open Encoding.Extra.Mixed (Data)
open MixedInput (inputs ok assembled)
open Replay (sizeBits)

variable {m P a : Nat} (hn : 3 ≤ a+1) {b : Data m P (a+1)}

def graph (m P : Nat) : Replay.Dag := fromInputs (inputs m P (a+1)) (bankB hn m P id)
def pins (m P N : Nat) : Bus := bankRoot m P N (inputs m P N)

theorem graph_size (m P : Nat) :
    (graph hn m P).size = inputs m P (a+1) + cost m P (a+1) :=
  congrArg (inputs m P (a+1) + ·) (bank_size hn m P id _)

/-- The compiled graph has the literal program gates, including on rejected
    descriptions. Its only input gates are the original mixed tape. -/
theorem graph_spec (m P : Nat) (xs : List Bool) :
    let C := graph hn m P
    let T := inputs m P (a+1)
    Safe T (bankB hn m P id T) ∧
    (∀ i, i < cost m P (a+1) → C.gate (T+i) = (bankB hn m P id T).gate i) ∧
    TapeWires (dagTrace C xs) (inputEnv xs) C.size (delay m P (a+1))
      (evalTape hn m P (inputEnv xs)) (pins m P (a+1)) := by
  let T := inputs m P (a+1)
  let B := bankB hn m P id
  have h := raw_spec hn (m := m) (P := P) (inputs_rep T B xs)
  rw [Nat.zero_add] at h
  obtain ⟨_,hs,he,hw⟩ := compile_spec (d := inputsDag T) (p := B) (x := xs) h
  refine ⟨hs, he, ?_⟩
  rw [graph_size, pins, ← bank_out hn m P id]
  exact hw

theorem graph_wires (ha : ok b = true) :
    TapeWires (dagTrace (graph hn m P) (List.ofFn b.bits)) b.env (graph hn m P).size
      (delay m P (a+1)) (send (Boot.bank hn b)) (pins m P (a+1)) := by
  have h := (graph_spec hn m P (List.ofFn b.bits)).2.2
  rw [MixedInput.input_eq, evalTape_eq hn ha] at h
  exact h

/-- A bound on *every* gate is available without a reachability oracle. -/
def layered (m P : Nat) := BooleanGraph.bounded (graph hn m P) (delay m P (a+1))

def outlets (m P : Nat) : Bus := fun i =>
  BooleanGraph.pin (graph hn m P) (delay m P (a+1)) (pins m P (a+1) i)

theorem bounded_wires {G : Replay.Dag} {xs : List Bool} {ρ : Env} {N d : Nat}
    {f : Tape P N} {y : Bus} (h : TapeWires (dagTrace G xs) ρ G.size d f y) :
    let C := BooleanGraph.bounded G d
    TapeWires (dagTrace C xs) ρ C.size d f (fun i => BooleanGraph.pin G d (y i)) := by
  intro C k
  obtain ⟨hi,he⟩ := BooleanGraph.pin_spec G (h k).lt (h k).depth
  exact ⟨hi, (he xs).trans (h k).eval, BooleanGraph.bounded_depth _ hi⟩

theorem bounded_size {G : Replay.Dag} {T k : Nat} (d : Nat) (hs : G.size ≤ (T+2)^k) :
    (BooleanGraph.bounded G d).size ≤ (T+2)^(k+1+k) := by
  have hh : BooleanGraph.height G d ≤ G.size := Nat.min_le_right _ _
  have hp : 0 < (T+2)^k := Nat.pow_pos (by omega)
  have hm := Nat.mul_le_mul_left ((T+2)^k) (by omega : 2 ≤ T+2)
  change (BooleanGraph.height G d+1)*G.size ≤ _
  rw [Nat.pow_add, Nat.pow_succ]
  exact Nat.mul_le_mul (by omega) hs

theorem layered_spec (m P : Nat) (xs : List Bool) :
    let C := layered hn m P
    TapeWires (dagTrace C xs) (inputEnv xs) C.size (delay m P (a+1))
      (evalTape hn m P (inputEnv xs)) (outlets hn m P) :=
  bounded_wires (graph_spec hn m P xs).2.2

theorem layered_wires (ha : ok b = true) :
    let C := layered hn m P
    TapeWires (dagTrace C (List.ofFn b.bits)) b.env C.size (delay m P (a+1))
      (send (Boot.bank hn b)) (outlets hn m P) := by
  have h := layered_spec hn m P (List.ofFn b.bits)
  rw [MixedInput.input_eq, evalTape_eq hn ha] at h
  exact h

theorem budget : ∃ e, ∀ m P a (hn : 3 ≤ a+1),
    let C := layered hn m P
    let T := inputs m P (a+1)
    C.inputs = T ∧ C.size ≤ (T+2)^e ∧ ∀ i, i < C.size → C.depth i ≤ depthConst * sizeBits T ^ 3 := by
  obtain ⟨k,hk⟩ := polynomial
  refine ⟨k+1+k, ?_⟩
  intro m P a hn C T
  refine ⟨rfl, ?_, fun _ hi => Nat.le_trans (BooleanGraph.bounded_depth _ hi) (cubic _ _ _)⟩
  exact bounded_size (G := graph hn m P) (delay m P (a+1)) ((graph_size hn m P).symm ▸ hk m P (a+1))

def delivered (b : Data m P (a+1)) : Tape P (a+1) := fun k =>
  (layered hn m P).eval (List.ofFn b.bits) (outlets hn m P k)

theorem delivered_eq (ha : ok b = true) : delivered hn b = send (Boot.bank hn b) :=
  funext fun k => (layered_wires hn ha k).eval

theorem initial (ha : ok b = true) : load (delivered hn b) =
    Slots.Mix.initial hn (assembled b) (grid P (a+1)) := by
  rw [delivered_eq hn ha, load, take_send, boot_receive hn ha]

theorem stage_zero (ha : ok b = true) :
    AtStage hn P 0 (assembled b) (load (delivered hn b)) ∧
    ∀ i, (assembled b).length ≤ i → load (delivered hn b) i = Spin.Coordinates.encode (Spin.scalar 0) := by
  rw [delivered_eq hn ha, boot_send hn ha,
    trajectory_load (row_capacity ha) (fun _ hi => front_fits hn ha (Nat.zero_le _) hi)]
  exact ⟨(front_schedule hn ha).stage (Nat.zero_le _), fun _ hi => iterate_outside hn _ _ 0 hi⟩

#print axioms graph_size
#print axioms graph_spec
#print axioms graph_wires
#print axioms layered_spec
#print axioms layered_wires
#print axioms budget
#print axioms delivered_eq
#print axioms initial
#print axioms stage_zero

end CCV.MixedBoot
