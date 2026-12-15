import CCV.SolveCursor.Base
import CCV.EngineCursor.Geom
import CCV.EngineCursor.Literal
import CCV.EngineCursor.Matrix

namespace CCV.SolveCursor
open BuildCursor StageCursor EngineCursor MixedDag SeriesDag

variable {z i : Nat} {g : Grid} {G : Matrix} {x : Wire} {X : Sharing.Bus}

private def doubleSeed (W : E) (g : Grid) (x : Wire) : Plan (Grid × Grid) :=
  chain (Literal.pos W 0) fun e => skip (g, fun r c => pickEq r c e x)

private theorem doubleSeed_models (W n : E) (hg : GridOK z i g G) (hx : BusOK z i x X) :
    Models z i (PairOK z i) (doubleSeed W g x) (doubleB (val z i W) (val z i n) G X 0) := by
  rw [doubleB]
  unfold doubleSeed
  exact (Literal.pos_models W 0).chain fun _ _ he =>
    skip_models ⟨hg, fun r c => pickEq_ok r c he hx⟩

private theorem doubleRounds (W n : Nat) (G : Matrix) (X : Sharing.Bus) :
    Rounds (doubleB W n G X) (fun _ => dblStepB W n 0) (dblN W n) := by
  constructor
  · intro t; rw [doubleB]
  · intro t U b
    simp only [dblStepB, Sharing.seqB, Sharing.parB, Sharing.pureB, Nat.add_zero, dblN]

private theorem double_at (W n : Nat) (G : Matrix) (X : Sharing.Bus) (b t : Nat) :
    (doubleB W n G X t b).out =
      let seed := (doubleB W n G X 0 b).out
      if t < 1 then seed else (dblStepB W n 0 seed (b + doubleN W n (t-1))).out := by
  dsimp only
  cases t with
  | zero => rfl
  | succ t =>
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, (doubleRounds W n G X).step]
    simp only [Sharing.seqB, doubleB_size]
    exact EngineCursor.double_out ..

variable (a : StageCursor.Alu) (W n : E)

/-- Only the output addresses can use the seed in place of the preceding pair. -/
private def doubleState (g : Grid) (x : Wire) (b t : E) : Grid × Grid :=
  let seed := (doubleSeed W g x b).out
  let addr := b + (W + (t-1)*dblSize W n)
  let prev := (dblStep a W n 0 seed addr).out
  (fun r c => pickLt t 1 (seed.1 r c) (prev.1 r c),
   fun r c => pickLt t 1 (seed.2 r c) (prev.2 r c))

private theorem doubleState_ok (hg : GridOK z i g G) (hx : BusOK z i x X) (b t : E) :
    PairOK z i (doubleState a W n g x b t)
      (doubleB (val z i W) (val z i n) G X (val z i t) (val z i b)).out := by
  have seed := (doubleSeed_models W n hg hx b).out
  let addr := b + (W + (t-1)*dblSize W n)
  have ha : val z i addr = val z i b + doubleN (val z i W) (val z i n) (val z i t - 1) := by
    rw [doubleN, ← val_dblSize]
    rfl
  have prev := (dblStep_models a W n 0 seed addr).out
  rw [ha] at prev
  have fst (r c : E) := pickLt_ok t 1 (seed.1 r c) (prev.1 r c)
  have snd (r c : E) := pickLt_ok t 1 (seed.2 r c) (prev.2 r c)
  rw [double_at]
  have one : val z i 1 = 1 := rfl
  by_cases h : val z i t < 1
  · simp only [one, ite_eq_left h] at fst snd ⊢
    exact ⟨fst, snd⟩
  · simp only [one, ite_eq_right h] at fst snd ⊢
    exact ⟨fst, snd⟩

def double (g : Grid) (x : Wire) (k : E) : Plan (Grid × Grid) :=
  BuildCursor.scan (dblSize W n) k (doubleSeed W g x) (fun _ => dblStep a W n 0)
    (doubleState a W n g x)

theorem double_models (hg : GridOK z i g G) (hx : BusOK z i x X) (k : E) :
    Models z i (PairOK z i) (double a W n g x k)
      (doubleB (val z i W) (val z i n) G X (val z i k)) := by
  have h := doubleRounds (val z i W) (val z i n) G X
  rw [← val_dblSize z i W n] at h
  unfold double
  refine BuildCursor.scan_models h (doubleSeed_models W n hg hx) ?_ ?_
  · exact fun b t _ => doubleState_ok a W n hg hx b t
  · exact fun _ _ _ _ hu => dblStep_models a W n 0 hu

#print axioms double_models

end CCV.SolveCursor
