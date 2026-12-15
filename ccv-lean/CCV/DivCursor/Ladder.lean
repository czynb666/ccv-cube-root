import CCV.BuildCursor.Tree
import CCV.DivCursor.Step

namespace CCV.DivCursor
open BuildCursor Sharing StageCursor

private theorem initial_gate {t q : Nat} (H s k b : Nat) (X : Bus) (hq : q < t) :
    (ladderB H t s X k b).gate q = (unitB t 0 b).gate q := by
  induction k with
  | zero =>
    rw [ladderB]
    simp only [seqB, unitB_size, unitN_eq, ite_eq_left hq]
  | succ k ih =>
    have low : q < ladderN H t k := by rw [ladderN, unitN_eq]; omega
    rw [ladderB]
    simp only [seqB, ladderB_size, ite_eq_left low, ih]

private theorem decode_round {H t k n q : Nat} (hn : n = ladderStepN H t)
    (lo : t ≤ q) (hi : q < ladderN H t k) :
    (q-t)/n < k ∧ (q-t)%n < ladderStepN H t ∧ q = ladderN H t ((q-t)/n) + (q-t)%n := by
  subst n
  rw [ladderN, unitN_eq] at hi ⊢
  obtain ⟨hj, hr, he, _⟩ := parB_decode (k := k) (n := ladderStepN H t)
    t (fun _ => pureB ()) (j := q-t) (by omega)
  rw [Nat.add_sub_of_le lo] at he
  exact ⟨hj, hr, he⟩

variable {z i H k : Nat} {h K : E} {x : Wire} {X : Bus}

private def roundSize (a : Alu) (h t : E) : E := (step a h t 0 0 0 0).size

private def prefixSize (a : Alu) (h t j : E) : E := t + j * roundSize a h t

private theorem zero_ok (z i : Nat) : BusOK z i 0 (fun _ => 0) := fun _ => rfl

private theorem val_roundSize (a : Alu) (t : E) (hh : val z i h = 2^H) :
    val z i (roundSize a h t) = ladderStepN H (val z i t) :=
  (step_models a t 0 hh (zero_ok z i) (zero_ok z i) 0).size.trans (ladderStepB_size ..)

private theorem val_prefixSize (a : Alu) (t j : E) (hh : val z i h = 2^H) :
    val z i (prefixSize a h t j) = ladderN H (val z i t) (val z i j) := by
  change val z i t + val z i j * val z i (roundSize a h t) = _
  rw [val_roundSize a t hh, ladderN, unitN_eq]

private theorem ladder_out (t s j b : Nat) (X : Bus) :
    (ladderB H t s X j b).out = if j < 1 then (X, (unitB t 0 b).out) else
      (ladderStepB H t 0 (fun _ => 0) (fun _ => 0) (b + ladderN H t (j-1))).out := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [ladderB, ite_eq_right (by omega), Nat.add_sub_cancel]
    simp only [seqB, ladderB_size]
    exact step_out ..

/-- Only the previous round's base is needed for either incoming bus. -/
private def pairAt (a : Alu) (h t : E) (x : Wire) (b j : E) : Wire × Wire :=
  let prev := (step a h t 0 0 0 (b + prefixSize a h t (j-1))).out
  (switch j 1 x prev.1, switch j 1 (a.unit t 0 b).out prev.2)

private theorem pairAt_ok (a : Alu) (t s b j : E) (hh : val z i h = 2^H)
    (hx : BusOK z i x X) :
    Both (BusOK z i) (BusOK z i) (pairAt a h t x b j)
      (ladderB H (val z i t) (val z i s) X (val z i j) (val z i b)).out := by
  have hu := (a.unit_models (z := z) (i := i) t 0 b).out
  have hp := (step_models a t 0 hh (zero_ok z i) (zero_ok z i)
    (b + prefixSize a h t (j-1))).out
  have hb : val z i (b + prefixSize a h t (j-1)) =
      val z i b + ladderN H (val z i t) (val z i j-1) :=
    congrArg (val z i b + ·) (val_prefixSize a t (j-1) hh)
  rw [hb] at hp
  rw [ladder_out]
  simp only [Both, apply_ite Prod.fst, apply_ite Prod.snd]
  exact ⟨switch_ok j 1 hx hp.1, switch_ok j 1 hu hp.2⟩

private def roundBlock (a : Alu) (h t s K : E) (x : Wire) (b j : E) : Block (Wire × Wire) :=
  let prev := pairAt a h t x b j
  step a h t (s * powAt K j) prev.1 prev.2 (b + prefixSize a h t j)

private theorem round_gate (a : Alu) (t s b j q : E) (hh : val z i h = 2^H)
    (hK : val z i K = 2^k) (hx : BusOK z i x X)
    {r : Nat} (hi : i < (z+2)^r) (hj : val z i j < k) (hq : val z i q < ladderStepN H (val z i t)) :
    ((roundBlock a h t s K x b j).emit q r).Spec z i
      ((ladderB H (val z i t) (val z i s) X k (val z i b)).gate
        (ladderN H (val z i t) (val z i j) + val z i q)) := by
  have hp := pairAt_ok a t s b j hh hx
  have hc := step_models a t (s * powAt K j) hh hp.1 hp.2 (b + prefixSize a h t j)
  have hs : val z i (s * powAt K j) = val z i s * 2^(val z i j) :=
    congrArg (val z i s * ·) (val_powAt j hK (Nat.le_of_lt hj))
  have hb : val z i (b + prefixSize a h t j) =
      val z i b + ladderN H (val z i t) (val z i j) :=
    congrArg (val z i b + ·) (val_prefixSize a t j hh)
  rw [hs, hb] at hc
  rw [ladderB_round _ _ _ hj hq]
  exact hc.gate q r hi (by rw [ladderStepB_size]; exact hq)

/-- A unit header followed by a variable number of fixed-stride rounds.
    Both the last output and the queried round are addressed directly. -/
def ladder (a : Alu) (h t s K : E) (x : Wire) : Plan (Wire × Wire) := fun b =>
  let n := roundSize a h t
  ⟨prefixSize a h t K.log, pairAt a h t x b K.log, fun q r =>
    dispatch q t ((a.unit t 0 b).emit q r)
      ((roundBlock a h t s K x b ((q-t)/n)).emit ((q-t)%n) r)⟩

theorem ladder_models (a : Alu) (t s : E) (hh : val z i h = 2^H)
    (hK : val z i K = 2^k) (hx : BusOK z i x X) :
    Models z i (Both (BusOK z i) (BusOK z i)) (ladder a h t s K x)
      (ladderB H (val z i t) (val z i s) X k) := by
  intro b
  refine ⟨?_, ?_, ?_⟩
  · rw [ladderB_size, ← val_log hK]
    exact val_prefixSize a t K.log hh
  · rw [← val_log hK]
    exact pairAt_ok a t s b K.log hh hx
  · intro q r hi hq
    rw [ladderB_size] at hq
    apply dispatch_spec
    · intro hu
      rw [initial_gate _ _ _ _ _ hu]
      exact (a.unit_models (z := z) (i := i) t 0 b).gate q r hi
        (by rw [unitB_size, unitN_eq]; exact hu)
    · intro lo
      obtain ⟨hj, hd, he⟩ := decode_round (val_roundSize a t hh) lo hq
      rw [he]
      let n := roundSize a h t
      exact round_gate a t s b ((q-t)/n) ((q-t)%n) hh hK hx hi hj hd

#print axioms ladder_models

end CCV.DivCursor
