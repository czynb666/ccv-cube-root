import CCV.MixedSchedule.Pipeline
import CCV.MixedSchedule.Bounds

namespace CCV.MixedSchedule.Loop

open Sharing
open Replay (sizeBits)
open MixedInput (inputs)
open Encoding.Extra.Mixed (Data)

variable {m P N a : Nat} (hn : 3 ≤ a+1) (q : Pass)

/-- With no records there are no archived ports. Only the static front end
    remains; its graph does not reserve a dummy vector of arbitrary dimension. -/
def active (m P : Nat) : Replay.Dag :=
  if P = 0 then MixedInput.circuit m P (a+1) else graph hn q m P

def flag (m P : Nat) := if P = 0 then MixedInput.flag m P (a+1) else (ports hn q m P).1 (4*P+2) 0

theorem active_flag (hq : P ≠ 0 → Implements hn q m P) (b : Data m P (a+1)) :
    (active hn q m P).eval (List.ofFn b.bits) (flag hn q m P) = MixedInput.ok b := by
  rw [active, flag]
  split
  · rfl
  next hp => exact ((graph_spec hn q (hq hp) b).2.2.panel (4*P+2)
      (by unfold MixedInput.bands; omega) 0 (by unfold MixedInput.pitch; omega)).eval

theorem active_size (hq : P ≠ 0 → Implements hn q m P) :
    (active hn q m P).size = inputs m P (a+1) +
      if P = 0 then MixedInput.cost m P (a+1) else cost q m P (a+1) := by
  rw [active]
  split
  · rfl
  next hp => exact (graph_spec hn q (hq hp) (⟨fun _ => false⟩ : Data m P (a+1))).1

theorem active_read (m P p : Nat) (xs : List Bool) (u : Model.Val (a+1)) :
    read hn q m P p xs u = if xs.length = inputs m P (a+1) ∧ p < 2*P then
      (line hn q m P p u).eval ((active hn q m P).eval xs) else false := by
  rw [read, active]
  split
  next h => rw [ite_eq_right (by omega : P ≠ 0)]
  next => rfl

private theorem power {f : Nat → Nat} (hf : Poly f) (k : Nat) : Poly (fun l => f l ^ k) := by
  induction k with
  | zero => simp only [Nat.pow_zero]; exact Poly.const 1
  | succ _ ih => simp only [Nat.pow_succ]; exact ih.mul hf

set_option exponentiation.threshold 640 in
/-- The size conclusion concerns the actual DAG through the port multiplexers;
    the one-hot expression on those wires is not charged as a DAG here. -/
theorem graph_poly {M R A : Nat → Nat} {Q : Nat → Pass} (hd : ∀ l, 3 ≤ A l + 1)
    (hq : ∀ l, R l ≠ 0 → Implements (hd l) (Q l) (M l) (R l))
    (hm : Poly M) (hr : Poly R) (ha : Poly A) (hs : Poly (fun l => (Q l).size)) :
    Poly (fun l => (active (hd l) (Q l) (M l) (R l)).size) := by
  let N := fun l => A l + 1
  have hN : Poly N := ha.add (Poly.const 1)
  have hb := Boot.size_poly hm hr ha hd
  have hi : Poly (fun l => inputs (M l) (R l) (N l)) := by
    apply hb.of_le
    intro l
    rw [(Boot.compiled (hd l) (M l) (R l) []).2.1]
    exact Nat.le_add_right ..
  have hf : Poly (fun l => inputs (M l) (R l) (N l) + MixedInput.cost (M l) (R l) (N l)) :=
    (power (hi.add (Poly.const 2)) 612).of_le fun _ => MixedInput.budget_poly ..
  have hw : Poly (fun l => width (R l) (N l)) := by
    apply (power (((hm.add hr).add hN).add (Poly.const 2)) 17).of_le
    exact fun l => Nat.le_trans (Nat.le_add_right _ 2) (Bounds.joint (M l) (R l) (N l)).1.word.poly
  have ht : Poly (fun l => stages (R l)) :=
    ((Poly.const 4096).mul (hr.add (Poly.const 1))).of_le (fun _ => Bounds.stages_le _)
  have hu : Poly (fun l => Route.total (R l) (N l)) :=
    (hr.twice.mul (hN.mul (hw.mul ((Poly.const 8).mul (((Poly.const 17).mul hr).add (Poly.const 1)))))).of_le
      (fun l => Route.cost_bound _ _)
  apply (hf.add ((hb.add (ht.mul hs)).add hu)).of_le
  intro l
  rw [active_size (hd l) (Q l) (hq l), (Boot.compiled (hd l) (M l) (R l) []).2.1]
  dsimp only [N, cost, size]
  split <;> omega

def lineDepth (P N : Nat) := Readout.latency P N 8 + 2*Series.rounds N + 7

theorem line_depth (m P p : Nat) (u : Model.Val (a+1)) :
    (line hn q m P p u).depth ≤ lineDepth P (a+1) := Route.line_depth ..

theorem line_budget (hp : 0 < P) :
    lineDepth P N ≤ 13000 * sizeBits (inputs m P N)^2 := by
  let L := inputs m P N
  let w := sizeBits L
  obtain ⟨hl,_,hb⟩ := Bounds.nonempty m N hp
  have hn : N ≤ L := by omega
  have hr : Series.rounds N ≤ w := (Series.rounds_spec ..).mpr
    (Nat.le_trans hn (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_of_lt Nat.lt_log2_self)))
  have hwb : w ≤ L+2 := (Nat.log2_lt (by omega : L+2 ≠ 0)).mpr Nat.lt_two_pow_self
  have hu : Bounds.Bound L 25 1 (Readout.work P N 8 + N) := by
    have hw : Bounds.Bound L 16 1 (width P N) := hb.word
    unfold Bounds.Bound at hw ⊢
    unfold Readout.work
    rw [Nat.pow_one] at hw ⊢
    omega
  have hW : 0 < w := Nat.succ_pos _
  have hs : Readout.height P N ≤ 25+w := by
    simpa only [Nat.one_mul, Readout.height, w] using
      hu.rounds_le (Nat.le_add_right (Readout.work P N 8 + N) 2)
  have prod := Nat.mul_le_mul (by omega : Readout.height P N ≤ 26*w)
    (by omega : 2*Readout.height P N+4 ≤ 56*w)
  rw [Nat.mul_mul_mul_comm, ← Nat.pow_two] at prod
  have : w ≤ w^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hW
  change lineDepth P N ≤ 13000 * w^2
  unfold lineDepth Readout.latency Words.Bits.layer
  omega

theorem depth_budget (hp : 0 < P) :
    latency q m P N + lineDepth P N ≤ stages P*q.delay + 4000000 * sizeBits (inputs m P N)^3 := by
  let L := inputs m P N
  let w := sizeBits L
  have hw : 0 < w := Nat.succ_pos _
  have h2 : w ≤ w^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hw
  have h3 : w^2 ≤ w^3 := Nat.pow_le_pow_right hw (by decide)
  have hb := (Bounds.nonempty m N hp).2.2
  have hr : Route.height P ≤ 1 + (5 + w) := by
    have := hb.rows.rounds_le (Nat.le_trans (Nat.le_max_right 1 (17*P)) (Nat.le_add_right _ 2))
    rw [Nat.one_mul] at this
    exact Nat.add_le_add_left this _
  have hfield : Boot.fieldDepth m P N ≤ 33*w+203 := by
    have h := MixedInput.rounds_le m P N
    rw [MixedInput.rounds, ite_eq_right (Nat.ne_of_gt hp)] at h
    change Encoding.Extra.Mixed.size m P N ≤ w+3 at h
    unfold Boot.fieldDepth MixedInput.short
    omega
  have hwid : Words.Bits.rounds (2*width P N+1) ≤ 18*w := by
    have h : width P N+2 < 2^(16+w) := by simpa only [Nat.one_mul] using hb.word.fits (by decide)
    have ht : 2*width P N+1 < 2^(16+w+1) := by rw [Nat.pow_succ]; omega
    exact Nat.le_trans ((Nat.log2_lt (by omega : 2*width P N+1 ≠ 0)).mpr ht) (by omega)
  have hc := Nat.pow_le_pow_left hwid 3
  rw [Nat.mul_pow] at hc
  have hboot : Boot.depth m P N ≤ Boot.fieldDepth m P N+1+620*Words.Bits.rounds (2*width P N+1)^3 :=
    Boot.laneD_le _ _
  have hline : lineDepth P N ≤ 13000*w^2 := line_budget hp
  have hfront : MixedInput.latency m P N ≤ 1152*w^2 := MixedInput.latency_le ..
  change latency q m P N + lineDepth P N ≤ stages P*q.delay + 4000000*w^3
  unfold latency delay
  omega

#print axioms active_flag
#print axioms active_size
#print axioms active_read
#print axioms graph_poly
#print axioms line_budget
#print axioms depth_budget

end CCV.MixedSchedule.Loop
