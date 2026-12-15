import CCV.MixedBoot.Base
import CCV.Sharing.Address

namespace CCV.MixedBoot

open Sharing Words MixedSchedule

variable {a : Nat} (hn : 3 ≤ a+1)

theorem back_size (s w p : Nat) (x y : Bus) (z : Nat) :
    (backB s w p x y z).size = backN w := by
  simp only [backB, seqB, gridTwosB_size, backN]
  rfl

theorem lane_size (s w p h : Nat) (src : Bus) (x y : Word) (z : Nat) :
    (laneB s w p h src x y z).size = laneN s w h := by
  simp only [laneB, seqB, patches, parB, back_size, laneN]

theorem coord_size (m P : Nat) (src : Bus) (k z : Nat) :
    (coordB hn m P src k z).size = stride m P (a+1) :=
  lane_size _ _ _ _ _ _ _ _

theorem array_size (m P : Nat) (src : Bus) (z : Nat) :
    (arrayB hn m P src z).size = coords P (a+1) * stride m P (a+1) := rfl

theorem bank_size (m P : Nat) (src : Bus) (z : Nat) :
    (bankB hn m P src z).size = cost m P (a+1) := by
  by_cases hp : P = 0
  · simp only [bankB, cost, ite_eq_left hp]
    rfl
  · simp only [bankB, cost, ite_eq_right hp, seqB, pureB, Nat.add_zero, array_size]

/-- Two fields in parallel bit blocks, followed by the zero and one gates. -/
def laneRoot (s w h z : Nat) : Bus := gridRoot (z + s*slots h + s*slots h + 1 + 1) w

/-- The flat output bus needs only dimensions and the starting gate number. -/
def bankRoot (m P N z : Nat) : Bus := fun k =>
  if P = 0 then z else
    laneRoot (shortWidth P N) (width P N) (Boot.fieldDepth m P N)
      (z + k / width P N * stride m P N) (k % width P N)

theorem back_root (s w p : Nat) (x y : Bus) (z j : Nat) :
    (backB s w p x y z).out j = gridRoot (z+1+1) w j := by
  simp only [backB, seqB, gridTwosB_root]
  rfl

theorem lane_root (s w p h : Nat) (src : Bus) (x y : Word) (z j : Nat) :
    (laneB s w p h src x y z).out j = laneRoot s w h z j := by
  simp only [laneB, seqB, patches, parB, back_root, laneRoot]

theorem coord_root (m P : Nat) (src : Bus) (k z j : Nat) :
    (coordB hn m P src k z).out j =
      laneRoot (shortWidth P (a+1)) (width P (a+1)) (Boot.fieldDepth m P (a+1)) z j :=
  lane_root _ _ _ _ _ _ _ _ _

theorem array_root (m P : Nat) (src : Bus) (z k j : Nat) :
    (arrayB hn m P src z).out k j =
      laneRoot (shortWidth P (a+1)) (width P (a+1)) (Boot.fieldDepth m P (a+1))
        (z + k * stride m P (a+1)) j := by
  simp only [arrayB, parB, coord_root]

theorem bank_root (m P : Nat) (src : Bus) (z k : Nat) :
    (bankB hn m P src z).out k = bankRoot m P (a+1) z k := by
  by_cases hp : P = 0
  · simp only [bankB, bankRoot, ite_eq_left hp]
    rfl
  · simp only [bankB, bankRoot, ite_eq_right hp, seqB, pureB, array_root]

theorem bank_out (m P : Nat) (src : Bus) (z : Nat) :
    (bankB hn m P src z).out = bankRoot m P (a+1) z :=
  funext (bank_root hn m P src z)

theorem bankRoot_pin {P N : Nat} (m z : Nat) (i : Fin (pad P)) (c : Fin N)
    (j : Fin (width P N)) :
    bankRoot m P N z (pin i c j) = if P = 0 then z else
      laneRoot (shortWidth P N) (width P N) (Boot.fieldDepth m P N)
        (z + (i.val*N+c.val) * stride m P N) j := by
  obtain ⟨hd, hm⟩ := lane_unpack (i.val*N+c.val) j.isLt
  simp only [bankRoot, pin, pair, hd, hm]

theorem laneRoot_bounds (s w h z : Nat) {j : Nat} (hj : j < 2*w+1) :
    z ≤ laneRoot s w h z j ∧ laneRoot s w h z j < z + laneN s w h := by
  have hi := lane_bound hj (show slots 3 - 1 < slots 3 by decide)
  simp only [laneRoot, gridRoot, root, laneN, backN, gridTwosN, packN, negateN, chooseN,
    Nat.add_assoc]
  constructor
  · exact Nat.le_add_right _ _
  · repeat apply Nat.add_lt_add_left
    exact hi

theorem bankRoot_bounds (m P N z : Nat) {k : Nat} (hk : k < coords P N * width P N) :
    z ≤ bankRoot m P N z k ∧ bankRoot m P N z k < z + cost m P N := by
  rw [bankRoot, cost]
  split
  · exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  · have hw : 0 < width P N := by unfold width; omega
    have hr := Nat.mul_le_mul_right (stride m P N) ((Nat.div_lt_iff_lt_mul hw).mpr hk)
    rw [Nat.succ_mul] at hr
    have hj := Nat.mod_lt k hw
    obtain ⟨hl, hu⟩ := laneRoot_bounds (shortWidth P N) (width P N) (Boot.fieldDepth m P N)
      (z + k / width P N * stride m P N) (j := k % width P N) (by omega)
    refine ⟨Nat.le_trans (Nat.le_add_right _ _) hl, Nat.lt_of_lt_of_le hu ?_⟩
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hr z

variable {g : Replay.Gen} {params : List Bool} {W space : Nat}

def fieldRoots (h z : Nat) : Bus := fun j => root (z + j*slots h) h

theorem patches_out (s h : Nat) (x : Word) (src : Bus) (z : Nat) :
    (patches s h x src z).out = fieldRoots h z := rfl

/-- Every allocated slot counts, including padding below a shallow expression. -/
def FieldRuns (g : Replay.Gen) (params : List Bool) (W space s h : Nat) (x : Word)
    (src : Bus) (z : Nat) : Prop :=
  ∀ j, j < s → ∀ t, t < slots h →
    GateRuns g params W space (z + j*slots h + t) (slot src h (x j) (z + j*slots h) t)

theorem patch_runs_iff (h : Nat) (e : Expr) (src : Bus) (z : Nat) :
    PackRuns g params W space z (patch h e src z) ↔
      ∀ t, t < slots h → GateRuns g params W space (z+t) (slot src h e z t) := Iff.rfl

theorem patches_blocks_iff (s h : Nat) (x : Word) (src : Bus) (z : Nat) :
    PackRuns g params W space z (patches s h x src z) ↔
      ∀ j, j < s → PackRuns g params W space (z + j*slots h) (patch h (x j) src (z + j*slots h)) :=
  PackRuns.par_iff (k := s) (n := slots h) (p := fun j => patch h (x j) src) (fun _ _ => rfl)

theorem patches_runs_iff (s h : Nat) (x : Word) (src : Bus) (z : Nat) :
    PackRuns g params W space z (patches s h x src z) ↔
      FieldRuns g params W space s h x src z := by
  simp only [patches_blocks_iff, patch_runs_iff, FieldRuns]

theorem lit_runs_iff (c : Bool) (z : Nat) :
    PackRuns g params W space z (treeLitB c z) ↔ GateRuns g params W space z (.lit c) := by
  constructor
  · exact fun r => r 0 (Nat.zero_lt_one)
  · intro r j hj
    change j < 1 at hj
    rw [show j = 0 by omega]
    exact r

def unpackRoots (w : Nat) (x : Bus) (z : Nat) : SignedBus :=
  if w = 0 then (z,x) else (x (w-1), fieldRoots 3 (z + unitN w + subN (Bits.rounds w) w))

theorem unpack_out (w : Nat) (x : Bus) (z : Nat) :
    (unpackB w x z).out = unpackRoots w x z := by cases w <;> rfl

def roundedRoots (w : Nat) (x : SignedBus) (z : Nat) : SignedBus :=
  (x.1, divMuxRoot (z + timesN (Bits.rounds (2*w)) w + lowN (2*w)) (nearestN (2*w)) (2*w))

theorem rounded_out (w : Nat) (x : SignedBus) (y u : Bus) (z : Nat) :
    (gridB w x y u z).out = roundedRoots w x z := by
  apply Prod.ext
  · rfl
  · funext j
    simp only [gridB, seqB, pureB, timesB_size, lowB_size, nearestB_root, roundedRoots]

/-- The arithmetic suffix can itself be split without evaluating any earlier pack. -/
theorem gridTwos_runs_iff (w : Nat) (x y u : Bus) (z : Nat) :
    PackRuns g params W space z (gridTwosB w x y u z) ↔
      let a := unpackRoots w x z
      let b := z + unpackN w
      let c := b + gridN w
      PackRuns g params W space z (unpackB w x z) ∧
      PackRuns g params W space b (gridB w a y u b) ∧
      PackRuns g params W space c (packB (2*w) (roundedRoots w a b) c) := by
  simp only [gridTwosB, PackRuns.seq_iff, unpackB_size, gridB_size, unpack_out, rounded_out]

def BackRuns (g : Replay.Gen) (params : List Bool) (W space s w p : Nat) (x y : Bus)
    (z : Nat) : Prop :=
  GateRuns g params W space z (.lit false) ∧
  GateRuns g params W space (z+1) (.lit true) ∧
  PackRuns g params W space (z+1+1) (gridTwosB w (signWire s z x)
    (fun j => if j < s then y j else z) (fun j => if j = p then z+1 else z) (z+1+1))

theorem back_runs_iff (s w p : Nat) (x y : Bus) (z : Nat) :
    PackRuns g params W space z (backB s w p x y z) ↔ BackRuns g params W space s w p x y z := by
  simp only [backB, PackRuns.seq_iff, lit_runs_iff, BackRuns]
  rfl

def LaneRuns (g : Replay.Gen) (params : List Bool) (W space s w p h : Nat)
    (src : Bus) (x y : Word) (z : Nat) : Prop :=
  let n := s*slots h
  FieldRuns g params W space s h x src z ∧
  FieldRuns g params W space s h y src (z+n) ∧
  BackRuns g params W space s w p (fieldRoots h z) (fieldRoots h (z+n)) (z+n+n)

theorem lane_runs_iff (s w p h : Nat) (src : Bus) (x y : Word) (z : Nat) :
    PackRuns g params W space z (laneB s w p h src x y z) ↔
      LaneRuns g params W space s w p h src x y z := by
  have sz (u : Word) (b : Nat) : (patches s h u src b).size = s*slots h := rfl
  simp only [laneB, PackRuns.seq_iff, patches_runs_iff, sz, patches_out, back_runs_iff, LaneRuns]

theorem coord_runs_iff (m P : Nat) (src : Bus) (k z : Nat) :
    PackRuns g params W space z (coordB hn m P src k z) ↔
      let q := part P a k
      LaneRuns g params W space (shortWidth P (a+1)) (width P (a+1)) (bits P (a+1))
        (Boot.fieldDepth m P (a+1)) src (num hn m q.1 q.2) (Boot.denominator hn m q.1 q.2) z := by
  simp only [coordB, lane_runs_iff]

theorem array_runs_iff (m P : Nat) (src : Bus) (z : Nat) :
    PackRuns g params W space z (arrayB hn m P src z) ↔
      ∀ k, k < coords P (a+1) → PackRuns g params W space (z + k*stride m P (a+1))
        (coordB hn m P src k (z + k*stride m P (a+1))) := by
  unfold arrayB
  exact PackRuns.par_iff (p := coordB hn m P src) (fun k _ => coord_size hn m P src k _)

theorem bank_array_iff (m P : Nat) (src : Bus) (z : Nat) :
    PackRuns g params W space z (bankB hn m P src z) ↔
      if P = 0 then GateRuns g params W space z (.lit false)
      else PackRuns g params W space z (arrayB hn m P src z) := by
  by_cases hp : P = 0 <;>
    simp only [bankB, hp, ite_true, ite_false, PackRuns.seq_iff, PackRuns.pure, and_true, lit_runs_iff]

/-- Only the nonempty branch has coordinate queries. Neither branch changes
    the parameter tape, address width, space budget or machine. -/
def BankRuns (g : Replay.Gen) (params : List Bool) (W space m P : Nat) (src : Bus) (z : Nat) : Prop :=
  if P = 0 then GateRuns g params W space z (.lit false) else
    ∀ k, k < coords P (a+1) →
      let q := part P a k
      LaneRuns g params W space (shortWidth P (a+1)) (width P (a+1)) (bits P (a+1))
        (Boot.fieldDepth m P (a+1)) src (num hn m q.1 q.2) (Boot.denominator hn m q.1 q.2)
        (z + k*stride m P (a+1))

theorem bank_runs_iff (m P : Nat) (src : Bus) (z : Nat) :
    PackRuns g params W space z (bankB hn m P src z) ↔ BankRuns hn g params W space m P src z := by
  simp only [bank_array_iff, array_runs_iff, coord_runs_iff, BankRuns]

#print axioms bank_size
#print axioms bank_root
#print axioms bank_out
#print axioms bankRoot_pin
#print axioms bankRoot_bounds
#print axioms patch_runs_iff
#print axioms patches_blocks_iff
#print axioms patches_runs_iff
#print axioms lit_runs_iff
#print axioms gridTwos_runs_iff
#print axioms back_runs_iff
#print axioms lane_runs_iff
#print axioms coord_runs_iff
#print axioms array_runs_iff
#print axioms bank_array_iff
#print axioms bank_runs_iff

end CCV.MixedBoot
