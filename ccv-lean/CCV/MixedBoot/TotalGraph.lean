import CCV.MixedBoot.TotalCost
import CCV.MixedBoot.Graph

namespace CCV.MixedBoot.Total

open Sharing Words MixedSchedule
open MixedSchedule.Route (TapeWires)
open MixedInput (inputs ok assembled)
open Encoding.Extra.Mixed (Data)
open Replay (sizeBits)

variable {m P a : Nat} (hn : 3 ≤ a+1) {b : Data m P (a+1)}

def roots (m P N z : Nat) : Bus := fun k =>
  if P = 0 then z else if k < coords P N * width P N then
    fieldRoots (Boot.fieldDepth m P N) (z+poolN m P N) k
  else 0

theorem bank_size (m P : Nat) (src : Bus) (z : Nat) :
    (bankB hn m P src z).size = gates m P (a+1) := by
  rw [bankB, gates]
  split
  next he => rw [MixedBoot.bank_size, cost, ite_eq_left he]
  next => rfl

theorem bank_out (m P : Nat) (src : Bus) (z : Nat) :
    (bankB hn m P src z).out = roots m P (a+1) z := by
  funext k
  rw [bankB, roots]
  split
  next he => rw [MixedBoot.bank_out, bankRoot, ite_eq_left he]
  next =>
    simp only [seqB, gatherB, batch, parB]
    split <;> rfl

def graph (m P : Nat) : Replay.Dag := fromInputs (inputs m P (a+1)) (bankB hn m P id)
def pins (m P N : Nat) : Bus := roots m P N (inputs m P N)

theorem graph_size (m P : Nat) :
    (graph hn m P).size = inputs m P (a+1) + gates m P (a+1) :=
  congrArg (inputs m P (a+1) + ·) (bank_size hn m P id _)

theorem compiled (b : Data m P (a+1)) :
    let T := inputs m P (a+1)
    let C := graph hn m P
    Safe T (bankB hn m P id T) ∧
    (∀ j, j < gates m P (a+1) → C.gate (T+j) = (bankB hn m P id T).gate j) ∧
    TapeWires (dagTrace C (List.ofFn b.bits)) b.env C.size (depth m P (a+1))
      (send (Boot.bank hn b)) (pins m P (a+1)) := by
  let T := inputs m P (a+1)
  let B := bankB hn m P id
  have hx := inputs_rep T B (List.ofFn b.bits)
  rw [MixedInput.input_eq] at hx
  have h := bank_spec hn (b := b) hx
  rw [Nat.zero_add] at h
  obtain ⟨_,hs,he,hw⟩ := compile_spec (d := inputsDag T) (p := B) (x := List.ofFn b.bits) h
  refine ⟨hs, he, ?_⟩
  rw [graph_size, pins, ← bank_out hn m P id]
  exact hw

def layered (m P : Nat) := BooleanGraph.bounded (graph hn m P) (depth m P (a+1))
def outlets (m P : Nat) : Bus := fun i =>
  BooleanGraph.pin (graph hn m P) (depth m P (a+1)) (pins m P (a+1) i)

theorem layered_wires (b : Data m P (a+1)) :
    let C := layered hn m P
    TapeWires (dagTrace C (List.ofFn b.bits)) b.env C.size (depth m P (a+1))
      (send (Boot.bank hn b)) (outlets hn m P) := bounded_wires (compiled hn b).2.2

theorem budget : ∃ e, ∀ m P a (hn : 3 ≤ a+1),
    let C := layered hn m P
    let T := inputs m P (a+1)
    C.inputs = T ∧ C.size ≤ (T+2)^e ∧
      ∀ i, i < C.size → C.depth i ≤ (depthConst+101) * sizeBits T ^ 3 := by
  obtain ⟨k,hk⟩ := polynomial
  refine ⟨k+1+k, ?_⟩
  intro m P a hn C T
  refine ⟨rfl, ?_, fun _ hi => Nat.le_trans (BooleanGraph.bounded_depth _ hi) (cubic _ _ _)⟩
  exact bounded_size (G := graph hn m P) (depth m P (a+1)) ((graph_size hn m P).symm ▸ hk m P (a+1))

def delivered (b : Data m P (a+1)) : Tape P (a+1) := fun k =>
  (layered hn m P).eval (List.ofFn b.bits) (outlets hn m P k)

theorem delivered_eq (b : Data m P (a+1)) : delivered hn b = send (Boot.bank hn b) :=
  funext fun k => (layered_wires hn b k).eval

theorem agreement (ha : ok b = true) : delivered hn b = MixedBoot.delivered hn b :=
  (delivered_eq hn b).trans (MixedBoot.delivered_eq hn ha).symm

theorem padding (ha : ok b = true) {i : Fin (pad P)} (hi : (assembled b).length ≤ i.val)
    (c : Fin (a+1)) (j : Fin (width P (a+1))) : delivered hn b (pin i c j) = false := by
  rw [delivered_eq hn, boot_send hn ha, save, send_pin, trajectory, snapshot_outside _ _ _ _ hi]
  simp

theorem initial (ha : ok b = true) :
    load (delivered hn b) = Slots.Mix.initial hn (assembled b) (grid P (a+1)) ∧
    AtStage hn P 0 (assembled b) (load (delivered hn b)) ∧
    ∀ i, (assembled b).length ≤ i → load (delivered hn b) i = Spin.Coordinates.encode (Spin.scalar 0) := by
  rw [agreement hn ha]
  exact ⟨MixedBoot.initial hn ha, stage_zero hn ha⟩

#print axioms bank_size
#print axioms bank_out
#print axioms graph_size
#print axioms compiled
#print axioms layered_wires
#print axioms budget
#print axioms delivered_eq
#print axioms agreement
#print axioms padding
#print axioms initial

end CCV.MixedBoot.Total
