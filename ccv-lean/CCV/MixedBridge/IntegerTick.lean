import CCV.MixedBridge.Tick
import CCV.MixedBridge.Circuit
import CCV.MixedCoefficients.System

namespace CCV.MixedBridge
open CCV.MixedSchedule CCV.Spin CCV.Slots
open MixedCoefficients (WordsIn Stored fractions entryBits)
open MixedSeries (Presents)

variable {P k i j : Nat} {hn : 3 ≤ k+1} {rs : List (Mix.Node (k+1))} {v : Tape P (k+1)}

def rowWords (v : Tape P (k+1)) (i : Nat) : WordsIn k :=
  (words v (lane k i 0),fun c => words v (lane k i (c.val+1)))

def entries (P k : Nat) : Source P k := fun j rs v =>
  fractions (MixedSchedule.bits P (k+1)) j rs (rowWords v) (pad P)

def precision (P k : Nat) :=
  entryBits k (MixedSchedule.bits P (k+1)) (width P (k+1)) (stages P)

theorem field_stored (v : Tape P (k+1)) (i : Fin (pad P)) (c : Fin (k+1)) :
    component (load v i) c * (2 : Rat)^MixedSchedule.bits P (k+1) = (words v (lane k i c) : Rat) ∧
    (words v (lane k i c)).natAbs ≤ 2^width P (k+1) := by
  rw [words_at, load, receive, dite_eq_left i.isLt, component_decode, Series.decode]
  refine ⟨Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide))),?_⟩
  have h := signed_int (takeBank v i c)
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le (width P (k+1)) 1)
  unfold Series.Signed Series.radix at h
  omega

theorem row_stored (v : Tape P (k+1)) (hi : i < pad P) :
    Stored (MixedSchedule.bits P (k+1)) (width P (k+1)) (rowWords v i) (load v i) := by
  refine ⟨field_stored v ⟨i,hi⟩ 0,fun c => ?_⟩
  simpa only [component,Fin.cases_succ,Fin.val_succ,rowWords] using field_stored v ⟨i,hi⟩ c.succ

theorem coefficients (hj : j ≤ stages P) (hp : rs.length ≤ pad P)
    (hs : AtStage hn P j rs (load v)) :
    Presents (variables P (k+1)) (entries P k j rs v)
        (MixedTensor.system hn (Mix.scale j) rs (load v) (pad P)) ∧
      SmallInput (variables P (k+1)) (precision P k) (entries P k j rs v) :=
  MixedCoefficients.certify hn hs.topo hj
    (fun _ hi => row_stored v (Nat.lt_of_lt_of_le hi hp)) (pad P) (degree P (k+1))

theorem supplies (hn : 3 ≤ k+1) (P : Nat) : Supplies hn (entries P k) :=
  fun _ _ _ hj hp hs _ => (coefficients (Nat.le_of_lt hj) hp hs).1

/-- The only run-time numerical input apart from the record table is a
    fixed-length bit tape. No `Rat` operation occurs in the iteration. -/
def integerTick (P k : Nat) : Tick P (k+1) := tick (entries P k)

theorem integer_correct (hn : 3 ≤ k+1) (P : Nat) : CorrectTick hn (integerTick P k) :=
  correct (supplies hn P)

theorem graph_word (hj : j ≤ stages P) (hp : rs.length ≤ pad P)
    (hs : AtStage hn P j rs (load v)) {t c : Nat} (ht : t < degree P (k+1))
    (hi : i < rs.length) (hc : c < k+1) :
    let m := coords P (k+1)
    let n := variables P (k+1)
    let addr := MixedTensor.start (pad P) k t i + c
    let R := entries P k j rs v
    let T := Mix.tables hn (Mix.scale j) rs (load v) (degree P (k+1))
    (word m n (precision P k) R addr : Rat) = MixedTensor.coord ((T i).coeff (t+1)) c *
      MixedSeries.power (MixedSeries.common n R) (MixedSeries.weight m addr) := by
  obtain ⟨hr,hb⟩ := coefficients hj hp hs
  exact stage_word hs (Nat.le_max_left ..) hp hr hb ht hi hc

#print axioms field_stored
#print axioms coefficients
#print axioms integer_correct
#print axioms graph_word

end CCV.MixedBridge
