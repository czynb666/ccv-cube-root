import CCV.MixedBoot.Query
import CCV.MixedSchedule.Loop

namespace CCV.MixedBoot.Total

open Sharing Words MixedSchedule
open MixedSchedule.Route (PanelWires TapeWires)
open Encoding.Extra.Mixed (Data)
open MixedInput (inputs ok)

variable {m P a z d : Nat} (hn : 3 ≤ a+1) {b : Data m P (a+1)} {v : Trace} {src : Bus}

theorem startup_eq (ha : ok b = true) : delivered hn b = Startup.delivered hn b :=
  (delivered_eq hn b).trans (Startup.delivered_eq hn ha).symm

theorem tracks (hx : Rep v b.env z d (inputs m P (a+1)) src Expr.var) :
    Spec v z (bankB hn m P src) (gates m P (a+1))
      (Loop.Tracks hn v (z+gates m P (a+1)) (d+depth m P (a+1)) b 0) :=
  (bank_spec hn (b := b) hx).map fun _ h => ⟨_, h, fun _ => rfl⟩

/-- Sequential allocation, parallel dependencies: the panel and the initial
    bank both read the original input at the original incoming depth. -/
def prepare (m P : Nat) (src : Bus) : Build (RowLayout.Grid × Bus) :=
  seqB (MixedInput.frontB m P (a+1) src) fun panel =>
  seqB (bankB hn m P src) fun tape => pureB (panel,tape)

def prepareN (m P N : Nat) := MixedInput.cost m P N + gates m P N
def prepareD (m P N : Nat) := max (MixedInput.latency m P N) (depth m P N)

theorem prepare_spec (hx : Rep v b.env z d (inputs m P (a+1)) src Expr.var) :
    Spec v z (prepare hn m P src) (prepareN m P (a+1)) fun out =>
      let top := z+prepareN m P (a+1)
      let endD := d+prepareD m P (a+1)
      PanelWires v b.env top endD b out.1 ∧
      TapeWires v b.env top endD (send (Boot.bank hn b)) out.2 := by
  rw [prepare, prepareN, ← Nat.add_assoc z]
  refine Spec.seq (MixedInput.front_spec (b := b) hx) ?_
  intro y hy
  have hp : PanelWires v b.env (z+MixedInput.cost m P (a+1)) (d+MixedInput.latency m P (a+1)) b y := hy
  refine rewire (fun u => (y,u)) (bank_spec hn (b := b)
    (hx.mono (Nat.le_add_right _ _) (Nat.le_refl d))) ?_
  intro u hu
  exact ⟨hp.mono (Nat.le_add_right _ _) (Nat.add_le_add_left (Nat.le_max_left _ _) _),
    hu.mono (Nat.le_refl _) (Nat.add_le_add_left (Nat.le_max_right _ _) _)⟩

set_option exponentiation.threshold 640 in
theorem prepare_budget : ∃ e, ∀ m P N,
    let T := inputs m P N
    T + prepareN m P N ≤ (T+2)^e ∧ prepareD m P N ≤ (depthConst+101)*Replay.sizeBits T ^ 3 := by
  obtain ⟨k,hk⟩ := polynomial
  refine ⟨max k 612 + 1, ?_⟩
  intro m P N T
  constructor
  · have h1 := Nat.le_trans (hk m P N) (Nat.pow_le_pow_right (by omega) (Nat.le_max_left k 612))
    have h2 := Nat.le_trans (MixedInput.budget_poly m P N)
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_right k 612))
    have hm := Nat.mul_le_mul_left ((T+2)^max k 612) (by omega : 2 ≤ T+2)
    rw [prepareN, Nat.pow_succ]
    unfold T at hm ⊢
    omega
  · refine Nat.max_le.mpr ⟨Nat.le_trans (MixedInput.latency_le _ _ _) ?_, cubic _ _ _⟩
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))

/-- Size, all-gate depth and delivery are simultaneous for one actual DAG.
    `b` ranges over all bit strings of the given arity, after construction. -/
theorem compiler : ∃ e, ∀ m P a (hn : 3 ≤ a+1),
    let C := layered hn m P
    let T := inputs m P (a+1)
    C.inputs = T ∧ C.size ≤ (T+2)^e ∧
    (∀ i, i < C.size → C.depth i ≤ (depthConst+101)*Replay.sizeBits T ^ 3) ∧
    ∀ b : Data m P (a+1), TapeWires (dagTrace C (List.ofFn b.bits)) b.env C.size
      (depth m P (a+1)) (send (Boot.bank hn b)) (outlets hn m P) := by
  obtain ⟨e,he⟩ := budget
  refine ⟨e, ?_⟩
  intro m P a hn
  obtain ⟨hi,hs,hd⟩ := he m P a hn
  exact ⟨hi,hs,hd,layered_wires hn⟩

#print axioms MixedBoot.formula_eq
#print axioms MixedBoot.raw_spec
#print axioms MixedBoot.bank_spec
#print axioms MixedBoot.budget
#print axioms field_eval
#print axioms candidate_val
#print axioms select_bank
#print axioms pool_spec
#print axioms gather_spec
#print axioms bank_spec
#print axioms compiled
#print axioms delivered_eq
#print axioms padding
#print axioms initial
#print axioms startup_eq
#print axioms tracks
#print axioms prepare_spec
#print axioms prepare_budget
#print axioms compiler
#print axioms interface
#print axioms replay_bit

end CCV.MixedBoot.Total
