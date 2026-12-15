import CCV.EngineCursor.Scan
import CCV.EngineCursor.Dimensions
import CCV.EngineCursor.Dot

namespace CCV.EngineCursor
open BuildCursor StageCursor Sharing SeriesDag Series

theorem double_layout (B m : Nat) (P : Pins) (Q : Mantissa.Lines) :
    Layout (idblB B m P Q) (fun t => dblStepB (width B m) m (2^t*B)) (dblN (width B m) m) := by
  constructor
  · intro t; rw [idblB]
  · intro t x b
    simp only [dblStepB, seqB, parB, pureB, Nat.add_zero, dblN]

private theorem cell_out (W m k k' b j l : Nat) (U V : Matrix × Matrix) :
    (dblCellB W m k U.1 U.2 j l b).out = (dblCellB W m k' V.1 V.2 j l b).out := by
  have dot_size (x y : Nat → Bus) (a : Nat) : (zdotB W m x y a).size = zdotN W m :=
    sDotWordB_size ..
  simp only [dblCellB, seqB, pureB, dot_size, pushB_size]
  rw [dot_out W m b (U.1 j) (fun a => U.1 a l) (V.1 j) (fun a => V.1 a l)]
  rfl

/-- The first result is a dot root and the second an add root. This is
    an address statement only: the actual gates still read both inputs. -/
theorem double_out (W m k k' b : Nat) (U V : Matrix × Matrix) :
    (dblStepB W m k U b).out = (dblStepB W m k' V b).out := by
  have root (j l a : Nat) := cell_out W m k k' a j l U V
  simp only [dblStepB, seqB, parB, pureB, root]

private theorem double_at (B m : Nat) (P : Pins) (Q : Mantissa.Lines) (b t : Nat) :
    (idblB B m P Q t b).out =
      let c := imatB B m P Q b
      if t < 1 then c.out else
        (dblStepB (width B m) m 0 c.out (b + c.size + (t-1)*dblN (width B m) m)).out := by
  dsimp only
  cases t with
  | zero => rw [idblB, ite_eq_left (by decide)]
  | succ t =>
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, idblB]
    simp only [seqB, (double_layout B m P Q).size t, idblB.eq_1, ← Nat.add_assoc]
    exact double_out ..

private def pickPair (t : E) (x y : Grid × Grid) : Grid × Grid :=
  (fun j l => pickLt t 1 (x.1 j l) (y.1 j l), fun j l => pickLt t 1 (x.2 j l) (y.2 j l))

private theorem pickPair_ok {z i : Nat} (t : E) {x y X Y} (hx : PairOK z i x X)
    (hy : PairOK z i y Y) : PairOK z i (pickPair t x y) (if val z i t < 1 then X else Y) := by
  have fst (j l : E) := pickLt_ok t 1 (hx.1 j l) (hy.1 j l)
  have snd (j l : E) := pickLt_ok t 1 (hx.2 j l) (hy.2 j l)
  have one : val z i 1 = 1 := rfl
  by_cases h : val z i t < 1
  · simp only [one, ite_eq_left h] at fst snd ⊢
    exact ⟨fst, snd⟩
  · simp only [one, ite_eq_right h] at fst snd ⊢
    exact ⟨fst, snd⟩

variable (M : MatrixOps) (B m : E) {z i : Nat} {p : Masks} {P : Pins} {q : Cols} {Q : Mantissa.Lines}

def doubleView (p : Masks) (q : Cols) (b t : E) : Grid × Grid :=
  let c := M.init B m p q b
  let addr := b + c.size + (t-1)*doubleD B m
  pickPair t c.out (M.step (w B m) m 0 c.out addr).out

theorem doubleView_ok (hp : MasksOK z i p P) (hq : ColsOK z i q Q) (b t : E) :
    PairOK z i (doubleView M B m p q b t) (idblB (val z i B) (val z i m) P Q
      (val z i t) (val z i b)).out := by
  have h := M.init_models B m hp hq b
  let addr := b + (M.init B m p q b).size + (t-1)*doubleD B m
  have ha : val z i addr = val z i b + (imatB (val z i B) (val z i m) P Q (val z i b)).size +
      (val z i t - 1)*dblN (width (val z i B) (val z i m)) (val z i m) := by
    rw [← h.size, ← val_doubleD]
    rfl
  have s := (M.step_models (w B m) m 0 h.out addr).out
  rw [ha, val_w] at s
  rw [double_at]
  exact pickPair_ok t h.out s

def doubles (p : Masks) (q : Cols) (k : E) : Plan (Grid × Grid) :=
  scan k (doubleD B m) (M.init B m p q) (doubleView M B m p q)
    (fun t => M.step (w B m) m (spanAt m t * B))

theorem doubles_models (hp : MasksOK z i p P) (hq : ColsOK z i q Q) (k : E)
    (hk : val z i k ≤ rounds (val z i m)) :
    Models z i (PairOK z i) (doubles M B m p q k)
      (idblB (val z i B) (val z i m) P Q (val z i k)) := by
  have h := double_layout (val z i B) (val z i m) P Q
  rw [← val_doubleD z i B m] at h
  unfold doubles
  refine scan_models h ?_ (doubleView_ok M B m hp hq) ?_
  · rw [idblB]; exact M.init_models B m hp hq
  · intro t ht x X hx
    have hs : val z i (spanAt m t * B) = 2 ^ val z i t * val z i B :=
      congrArg (· * val z i B) (val_spanAt z i m t (Nat.le_trans (Nat.le_of_lt ht) hk))
    rw [← hs, ← val_w]
    exact M.step_models _ _ _ hx

def geom (p : Masks) (q : Cols) : Plan Grid :=
  chain (doubles M B m p q (roundsE m)) fun U => skip U.2

theorem geom_models (hp : MasksOK z i p P) (hq : ColsOK z i q Q) :
    Models z i (GridOK z i) (geom M B m p q) (geomB (val z i B) (val z i m) P Q) := by
  unfold geom geomB
  rw [← val_roundsE z i m]
  exact (doubles_models M B m hp hq (roundsE m) (Nat.le_of_eq (val_roundsE ..))).chain
    fun _ _ hu => skip_models hu.2

#print axioms double_out
#print axioms doubleView_ok
#print axioms doubles_models
#print axioms geom_models

end CCV.EngineCursor
