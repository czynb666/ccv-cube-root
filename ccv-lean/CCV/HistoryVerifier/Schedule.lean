import CCV.HistoryVerifier.Loop
import CCV.HistoryVerifier.Machine
import CCV.Generator.ParamBits

namespace CCV.HistoryVerifier.Schedule
open Replay Prog

/-- State and input head, then (head, write-enable, one address per
    symbol bit) per work tape. Columns are words in little-endian order. -/
def fields (M : Machine) := 2 + M.tapes * (2+M.width)

abbrev Raw (M : Machine) (W : Nat) := Fin (fields M) → Fin W → Option Bool
abbrev Values (M : Machine) := Fin M.tapes → Fin M.width → Option Bool
abbrev Entry (M : Machine) (W : Nat) := Raw M W × Values M

variable {M : Machine} {W : Nat}

def column (i : Fin M.tapes) (j : Fin (2+M.width)) : Fin (fields M) :=
  ⟨2 + i.val*(2+M.width) + j.val, by
    have h := Nat.mul_le_mul_right (2+M.width) i.isLt
    rw [Nat.succ_mul] at h
    unfold fields; omega⟩

def field (r : Raw M W) (j : Fin (fields M)) : Nat :=
  num (List.ofFn fun k => (r j k).getD false)

theorem field_lt (r : Raw M W) (j : Fin (fields M)) : field r j < 2^W := by
  simpa only [field, List.length_ofFn] using
    Generator.Param.num_lt (List.ofFn fun k => (r j k).getD false)

def stateNo (r : Raw M W) := field r ⟨0, by unfold fields; omega⟩
def inputPos (r : Raw M W) := field r ⟨1, by unfold fields; omega⟩
def workPos (r : Raw M W) (i : Fin M.tapes) := field r (column i ⟨0, by omega⟩)
def enable (r : Raw M W) (i : Fin M.tapes) := field r (column i ⟨1, by omega⟩)
def address (r : Raw M W) (i : Fin M.tapes) (k : Fin M.width) :=
  field r (column i ⟨2+k.val, by omega⟩)

def unpack (r : Raw M W) (out : Nat → Option Bool) : Entry M W :=
  (r, fun i k => out (address r i k))

def ready (r : Raw M W) : Bool := testAll fun i => testAll fun j => (r i j).isSome

/-- A dummy default is used for failed reads, independently of the
    validity bit. Only enabled writes require actual output ports. -/
def valid (u : Entry M W) : Bool :=
  ready u.1 && decide (stateNo u.1 < M.states) && testAll fun i =>
    decide (enable u.1 i = 0) ||
      (decide (enable u.1 i = 1) && testAll fun k => (u.2 i k).isSome)

def decode (u : Entry M W) : Row M :=
  ⟨if h : stateNo u.1 < M.states then ⟨_, h⟩ else M.start, inputPos u.1, workPos u.1,
   fun i => if enable u.1 i = 1 then some (fun k => (u.2 i k).getD false) else none⟩

theorem valid_iff {r : Raw M W} {out : Nat → Option Bool} :
    valid (unpack r out) = true ↔
      (∀ j k, (r j k).isSome = true) ∧ stateNo r < M.states ∧
      ∀ i, enable r i = 0 ∨ (enable r i = 1 ∧ ∀ k, (out (address r i k)).isSome = true) := by
  simp only [valid, unpack, ready, testAll_iff, Bool.and_eq_true, Bool.or_eq_true, and_assoc]
  refine and_congr_right fun _ => and_congr ⟨of_decide_eq_true, decide_eq_true⟩ ?_
  exact forall_congr' fun i => or_congr ⟨of_decide_eq_true, decide_eq_true⟩
    (and_congr ⟨of_decide_eq_true, decide_eq_true⟩ Iff.rfl)

def gather {n m : Nat} (f : Fin n → Fin m → Prog (Option Bool)) :=
  collect (fun _ => none) fun i => collect none (f i)

def gatherCost (n m b : Nat) :=
  collectCost n (Fin m → Option Bool) (collectCost m (Option Bool) b)

theorem gather_run {n m b : Nat} {f : Fin n → Fin m → Prog (Option Bool)}
    {x : Fin n → Fin m → Option Bool} (h : ∀ i j, (f i j).Runs b (x i j)) :
    (gather f).Runs (gatherCost n m b) x :=
  collect_run _ fun i => collect_run _ (h i)

def load (M : Machine) (W : Nat) (get : Fin (fields M) → Fin W → Prog (Option Bool))
    (port : Nat → Prog (Option Bool)) : Prog (Entry M W) :=
  (gather get).bind fun r =>
  (gather fun i k => port (address (M := M) r i k)).bind fun v =>
  .ret (r, v)

def loadCost (M : Machine) (W b c : Nat) :=
  max (gatherCost (fields M) W b) (width (Raw M W) +
    max (gatherCost M.tapes M.width c) (width (Values M) + width (Entry M W)))

theorem load_run {b c : Nat} {get : Fin (fields M) → Fin W → Prog (Option Bool)}
    {port : Nat → Prog (Option Bool)} {r : Raw M W} {out : Nat → Option Bool}
    (hg : ∀ i j, (get i j).Runs b (r i j)) (hp : ∀ j, (port j).Runs c (out j)) :
    (load M W get port).Runs (loadCost M W b c) (unpack r out) := by
  unfold load loadCost
  refine Prog.Runs.bind (gather_run hg) ?_
  refine Prog.Runs.bind (gather_run (fun i k => hp (address r i k))) ?_
  exact ret_run _

#print axioms field_lt
#print axioms valid_iff
#print axioms load_run

end CCV.HistoryVerifier.Schedule
