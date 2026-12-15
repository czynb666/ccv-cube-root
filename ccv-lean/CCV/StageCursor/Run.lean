import CCV.StageCursor.Bank

namespace CCV.StageCursor
open BuildCursor IndexExpr SeriesDag.Dynamic

variable (A : Alu) (F : Mant) (G : Engine)
variable {z i : Nat} {p : Masks} {P : SeriesDag.Pins}

def segment (m B b q j : E) (p : Masks) (r : Nat) : MuxCursor.Code :=
  let s := offset m B j
  (step F G m B j p (bank m B b j) (b+s)).emit (q-s) r

private theorem relative {α β : Type} {a : Plan α} {d : Sharing.Build β} {R : α → β → Prop}
    {k r t : Nat} {q s b : E} {g : Replay.Gate} (hm : Models z i R a d)
    (hi : i < (z+2)^r) (he : val z i s = k) (hd : ∀ n, (d n).size = t)
    (lo : k ≤ val z i q) (hu : val z i q < k+t)
    (hg : g = (d (val z i b+k)).gate (val z i q-k)) :
    ((a (b+s)).emit (q-s) r).Spec z i g := by
  have hb : val z i (b+s) = val z i b+k := congrArg (val z i b + ·) he
  have hq : val z i (q-s) = val z i q-k := congrArg (val z i q - ·) he
  rw [hg,← hb,← hq]
  exact (hm _).gate _ _ hi (by rw [hd,hq]; omega)

theorem segment_spec (m B b q h j : E) (hp : MasksOK z i p P) (r : Nat) (hi : i < (z+2)^r)
    (found : val z i j < val z i h ∧ iterateN (val z i m) (val z i B) (val z i j) ≤ val z i q ∧
      val z i q < iterateN (val z i m) (val z i B) (val z i j+1)) :
    (segment F G m B b q j p r).Spec z i
      ((iterateB (val z i m) (val z i B) P (val z i h) (val z i b)).gate (val z i q)) := by
  have hx := step_gate (m := val z i m) (B := val z i B) (b := val z i b) (p := P)
    (q := val z i q) (j := val z i j) (h := val z i h) found.1 found.2.1 found.2.2
  exact relative (b := b) (q := q) (s := offset m B j) (t := stepN (val z i m) (val z i B) (val z i j))
    (g := (iterateB (val z i m) (val z i B) P (val z i h) (val z i b)).gate (val z i q))
    (k := iterateN (val z i m) (val z i B) (val z i j))
    (step_models F G m B j hp (bank_ok z i m B b j)) hi (eval_offset m B j z (arg i))
    (fun n => step_size (val z i m) (val z i B) (val z i j) n P
      (bankAt (val z i m) (val z i B) (val z i b) (val z i j))) found.2.1 found.2.2 hx

def iterate (m B h : E) (p : Masks) : Plan State := fun b =>
  ⟨offset m B h,bank m B b h,fun q r =>
    dispatch q (offset m B 0) ((initial A B b).emit q r) (segment F G m B b q (seek m B q h) p r)⟩

theorem iterate_models (m B h : E) (hp : MasksOK z i p P) :
    Models z i (StateOK z i) (iterate A F G m B h p) (iterateB (val z i m) (val z i B) P (val z i h)) := by
  intro b
  refine ⟨(eval_offset m B h z (arg i)).trans (iterate_size ..).symm,?_,?_⟩
  · rw [iterate_out]
    exact bank_ok z i m B b h
  intro q r hi hq
  rw [iterate_size] at hq
  apply dispatch_spec (j := q) (n := offset m B 0)
  · intro lo
    have hs : val z i q < iterateN (val z i m) (val z i B) 0 :=
      Nat.lt_of_lt_of_eq lo (eval_offset m B 0 z (arg i))
    rw [prefix_gate (Nat.zero_le _) hs,iterateB]
    exact (initial_models A z i B b).gate q r hi hs
  · intro lo
    refine segment_spec F G m B b q h (seek m B q h) hp r hi (seek_spec m B q h z (arg i) ?_ hq)
    exact Nat.le_trans (Nat.le_of_eq (eval_offset m B 0 z (arg i)).symm) lo

def precision (m h : E) : E := 40 * ((8+m+h-1).log + 1)

def run (m h : E) (p : Masks) : Plan (E → E) :=
  let B := precision m h
  chain (iterate A F G m B h p) (F.test m B h)

theorem run_models (m h : E) (hp : MasksOK z i p P) :
    Models z i (Table z i (PinOK z i)) (run A F G m h p) (runB (val z i m) (val z i h) P) := by
  apply (iterate_models A F G m (precision m h) h hp).chain
  exact fun _ _ hs => F.test_models m (precision m h) h hs

#print axioms segment_spec
#print axioms iterate_models
#print axioms run_models

end CCV.StageCursor
