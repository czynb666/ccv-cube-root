import CCV.MixedBridge.Transition
import CCV.MixedSchedule.Steps

namespace CCV.MixedBridge
open CCV.MixedSchedule CCV.Spin CCV.Slots
open MixedSeries (System Fraction Presents Represents)

variable {P k i j : Nat} {hn : 3 ≤ k+1} {rs : List (Mix.Node (k+1))}
  {v : Tape P (k+1)} {R : System Fraction}

def words (v : Tape P (k+1)) : Series.IVec := fun a =>
  if hi : a/(k+1) < pad P then
    (takeBank v ⟨_,hi⟩ ⟨a%(k+1),Nat.mod_lt _ (Nat.succ_pos _)⟩).toInt
  else 0

theorem words_at (v : Tape P (k+1)) (i : Fin (pad P)) (c : Fin (k+1)) :
    words v (lane k i.val c.val) = (takeBank v i c).toInt := by
  have h := Sharing.lane_unpack i.val c.isLt
  simp only [words,lane,h.1,h.2,dite_eq_left i.isLt]

theorem component_at (u : Coordinates.Data k) (c : Fin (k+1)) :
    MixedTensor.coord (Coordinates.decode u) c.val = component u c := by
  cases c using Fin.cases with
  | zero => rfl
  | succ t =>
    rw [Fin.val_succ,MixedTensor.coord,dite_eq_left t.isLt]
    change (Coordinates.encode (Coordinates.decode u)).2 t = _
    rw [Coordinates.encode_decode]; rfl

theorem words_exact (v : Tape P (k+1)) (i : Fin (pad P)) (c : Fin (k+1)) :
    Represents ⟨words v (lane k i.val c.val),grid P (k+1)⟩ (constant (load v) (lane k i.val c.val)) := by
  have h := old_exact (p := pad P) (y := load v) (b := MixedSchedule.bits P (k+1))
    (fun i _ => received_grid (takeBank v) i) i.isLt c.isLt
  rw [old, constant_at _ i.val c.isLt,component_at,load,received_int] at h
  rw [words_at,constant_at _ i.val c.isLt,component_at]
  exact h

theorem code_pack (P : Nat) (A : Mat (k+1)) (c : Fin (k+1)) :
    packCell P (Coordinates.encode (Grid.rounded (grid P (k+1)) A)) c =
      BitVec.ofInt (width P (k+1)) (Grid.code (grid P (k+1)) (MixedTensor.coord A c.val)) := by
  have eq (x : Rat) : Series.encode (MixedSchedule.bits P (k+1))
      (Grid.decode (grid P (k+1)) (Grid.code (grid P (k+1)) x)) = Grid.code (grid P (k+1)) x := by
    rw [Grid.decode,grid,Rat.natCast_pow,Rat.natCast_ofNat]
    exact encode_decoded _ _
  rw [packCell]
  apply congrArg (BitVec.ofInt _)
  cases c using Fin.cases with
  | zero => exact eq A.a
  | succ t =>
    rw [Fin.val_succ,MixedTensor.coord,dite_eq_left t.isLt]
    simp only [component, Fin.cases_succ, Coordinates.encode]
    rw [Grid.rounded_coord _ A t.castSucc t.isLt]
    exact eq _

/-- The new bank only reads integer results, with explicit zero padding. -/
def write (P k count : Nat) (z : Series.IVec) : Bank P (k+1) := fun i c =>
  if i.val < count then BitVec.ofInt (width P (k+1)) (z (lane k i.val c.val)) else 0

def next (P k count : Nat) (R : System Fraction) (v : Tape P (k+1)) : Tape P (k+1) :=
  send (write P k count (codes (coords P (k+1)) (degree P (k+1)) (grid P (k+1)) R (words v)))

theorem next_eq (hp : rs.length ≤ pad P) (hs : AtStage hn P j rs (load v))
    (hr : Presents (variables P (k+1)) R (MixedTensor.system hn (Mix.scale j) rs (load v) (pad P))) :
    next P k rs.length R v = save P (reference hn P j rs (load v)) := by
  apply congrArg send
  funext i c
  rw [write]
  split
  next hi =>
    have pos : 0 < pad P := Nat.le_max_left _ _
    have h := code_eq hs pos hp hr hi c.isLt (words_exact v i c)
    rw [coords,h,snapshot,reference,Mix.advance,Table.next,code_pack]
  next hi =>
    have he : reference hn P j rs (load v) i.val = Coordinates.encode (scalar 0) :=
      advance_outside hn (Mix.scale j) (load v) _ _ (Nat.le_of_not_lt hi)
    exact (snapshot_zero he c).symm

abbrev Source (P k : Nat) := Nat → List (Mix.Node (k+1)) → Tape P (k+1) → System Fraction

def tick (f : Source P k) : Tick P (k+1) := fun j rs v => next P k rs.length (f j rs v) v

def Supplies (hn : 3 ≤ k+1) (f : Source P k) :=
  ∀ j rs v, j < stages P → rs.length ≤ pad P → AtStage hn P j rs (load v) →
    (∀ i, rs.length ≤ i → load v i = Coordinates.encode (scalar 0)) →
    Presents (variables P (k+1)) (f j rs v) (MixedTensor.system hn (Mix.scale j) rs (load v) (pad P))

theorem correct {f : Source P k} (h : Supplies hn f) : CorrectTick hn (tick f) :=
  fun j rs v hj hp hs hz => next_eq hp hs (h j rs v hj hp hs hz)

def canonical (hn : 3 ≤ k+1) (P : Nat) : Source P k := fun j rs v =>
  MixedSeries.present (MixedTensor.system hn (Mix.scale j) rs (load v) (pad P))

theorem canonical_tick (hn : 3 ≤ k+1) (P : Nat) : CorrectTick hn (tick (canonical hn P)) :=
  correct fun _ _ _ _ _ _ _ => MixedSeries.present_eq _ _

#print axioms words_exact
#print axioms code_pack
#print axioms next_eq
#print axioms correct
#print axioms canonical_tick

end CCV.MixedBridge
