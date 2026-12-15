import CCV.MixedOut.Joined
import CCV.MixedOut.Layered

namespace CCV.MixedOut

open MixedSchedule Sharing
open MixedInput (inputs)
open Encoding.Extra.Mixed (Data)
open BooleanGraph (bounded bounded_depth)

variable {P m a n : Nat}

def Output.remap (w : Output n) (f : Nat → Nat) : Output n :=
  ⟨w.raw.remap f,fun p u => f (w.line p u)⟩

theorem OutputWires.layer {D : Replay.Dag} {xs : List Bool} {ρ : Env} {d : Nat}
    {b : Data m P n} {w : Output n} (h : OutputWires (dagTrace D xs) ρ D.size d b w) :
    OutputWires (dagTrace (bounded D d) xs) ρ (bounded D d).size d b
      (w.remap (BooleanGraph.pin D d)) := by
  obtain ⟨y,hy,he⟩ := h.raw
  exact ⟨⟨y,hy.layer,he⟩,fun p hp u => layer_bit (h.line p hp u)⟩

namespace Joined

variable (hn : 3 ≤ a+1) (q : Loop.Pass)

theorem graph_size (hq : P ≠ 0 → Loop.Implements hn q m P) :
    (graph hn q m P).size = (Loop.active hn q m P).size + extra P (a+1) := by
  have hs := (graph_spec hn q hq (⟨fun _ => false⟩ : Data m P (a+1))).1
  rw [hs, Loop.active_size hn q hq, charge]
  split
  next h => simp only [h, extra, tailN, maskN, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
  next => exact (Nat.add_assoc ..).symm

theorem extra_le (m P n : Nat) : extra P n ≤ (inputs m P n + 2)^30 :=
  Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left (tailN P n) (Route.total P n)) _)
    (checked_budget m P n).1

theorem delay_le (m P n : Nat) :
    delay q m P n ≤ stages P*q.delay + 4000501 * Replay.sizeBits (inputs m P n)^3 := by
  let s := Replay.sizeBits (inputs m P n)
  have h2 : s^2 ≤ s^3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have h0 : MixedInput.latency m P n ≤ 1152*s^2 := MixedInput.latency_le ..
  change delay q m P n ≤ stages P*q.delay + 4000501*s^3
  rw [delay]
  split
  · omega
  next hp =>
    have hl : Loop.latency q m P n + Loop.lineDepth P n ≤ stages P*q.delay + 4000000*s^3 :=
      Loop.depth_budget q (Nat.pos_of_ne_zero hp)
    have ht : totalD P n + 1 ≤ 501*s^2 := (checked_budget ..).2
    rw [totalD, ite_eq_right hp] at ht
    unfold tailD; omega

def layered (m P : Nat) := bounded (graph hn q m P) (delay q m P (a+1))
def outlets (m P : Nat) :=
  (ports hn q m P).remap (BooleanGraph.pin (graph hn q m P) (delay q m P (a+1)))

theorem layered_spec (hq : P ≠ 0 → Loop.Implements hn q m P) (b : Data m P (a+1)) :
    let C := layered hn q m P
    OutputWires (dagTrace C (List.ofFn b.bits)) b.env C.size (delay q m P (a+1)) b (outlets hn q m P) :=
  (graph_spec hn q hq b).2.2.2.layer

theorem layered_depth (m P : Nat) :
    let C := layered hn q m P
    C.inputs = inputs m P (a+1) ∧ ∀ i, i < C.size →
      C.depth i ≤ stages P*q.delay + 4000501 * Replay.sizeBits (inputs m P (a+1))^3 :=
  ⟨rfl,fun _ hi => Nat.le_trans (bounded_depth (graph hn q m P) hi) (delay_le q ..)⟩

/-- The schedule's graph bound now includes the entire Boolean output
    stage. No polynomial cost hypothesis is needed for the readout itself. -/
theorem polynomial {M R A : Nat → Nat} {Q : Nat → Loop.Pass} (hd : ∀ l, 3 ≤ A l + 1)
    (hq : ∀ l, R l ≠ 0 → Loop.Implements (hd l) (Q l) (M l) (R l))
    (hm : Poly M) (hr : Poly R) (ha : Poly A) (hs : Poly (fun l => (Q l).size)) :
    Poly (fun l => (graph (hd l) (Q l) (M l) (R l)).size) ∧
    Poly (fun l => (layered (hd l) (Q l) (M l) (R l)).size) := by
  have h0 := Loop.graph_poly hd hq hm hr ha hs
  obtain ⟨k,hk⟩ := h0.add (Poly.const 2)
  have he : Poly (fun l => extra (R l) (A l+1)) := by
    refine ⟨k*30,fun l => ?_⟩
    have hl : inputs (M l) (R l) (A l+1) ≤ (Loop.active (hd l) (Q l) (M l) (R l)).size := by
      rw [Loop.active_size (hd l) (Q l) (hq l)]
      exact Nat.le_add_right ..
    rw [Nat.pow_mul]
    exact Nat.le_trans (extra_le ..) (Nat.pow_le_pow_left (Nat.le_trans (Nat.add_le_add_right hl 2) (hk l)) _)
  have h : Poly (fun l => (graph (hd l) (Q l) (M l) (R l)).size) :=
    (h0.add he).of_le (fun l => Nat.le_of_eq (graph_size (hd l) (Q l) (hq l)))
  exact ⟨h,((h.add (Poly.const 1)).mul h).of_le fun _ =>
    Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.min_le_right _ _))⟩

#print axioms graph_size
#print axioms extra_le
#print axioms delay_le
#print axioms layered_spec
#print axioms layered_depth
#print axioms polynomial

end Joined
end CCV.MixedOut
