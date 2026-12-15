import CCV.SolveCursor.Base

namespace CCV.SolveCursor
open BuildCursor StageCursor MixedCursor MixedDag Sharing Series

private def clipB (m t : Nat) (x : Bus) (y : Lines) : Lines :=
  fun j => if MixedSeries.level m j < 2^t then y j else x

private def clip (m n t : E) (x : Wire) (y : Cols) : Cols :=
  fun j => EngineCursor.pickLt (lev m j) (EngineCursor.spanAt (n+1) t) (y j) x

private theorem clip_ok {z i : Nat} (m n t : E) {x X y Y}
    (ht : val z i t ≤ rounds (val z i n + 1)) (hx : BusOK z i x X) (hy : ColsOK z i y Y) :
    ColsOK z i (clip m n t x y) (clipB (val z i m) (val z i t) X Y) := by
  intro j
  change val z i t ≤ rounds (val z i (n+1)) at ht
  have h := EngineCursor.pickLt_ok (lev m j) (EngineCursor.spanAt (n+1) t) (hy j) hx
  rw [val_lev, EngineCursor.val_spanAt z i (n+1) t ht] at h
  exact h

/-- At round zero every level is at least one, so the same mask returns the seed.
    Only output addresses, not gates, can use the constant input column. -/
private theorem loop_out (W m n : Nat) (p : MixedSeries.System Bus) (x : Bus) (t b : Nat) :
    (loopB W m n p x t b).out = clipB m t x
      (passB W m n p x (fun _ => x) (b + (t-1) * passN W n)).out := by
  cases t with
  | zero =>
    funext j
    have hj : ¬ MixedSeries.level m j < 2^0 :=
      Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le (j / m)))
    simp only [loopB, pureB, clipB, ite_eq_right hj]
  | succ t =>
    rw [loopB]
    simp only [seqB, pureB, loopB_size, Nat.succ_sub_one]
    exact congrArg (clipB m (t+1) x) (pass_out ..)

def loop (s : PassOps) (W m n : E) (p : Sys Wire) (x : Wire) (k : E) : Plan Cols :=
  scan (s.size W n) k (skip (fun _ => x))
    (fun t a => chain (s.run W m n p x a) fun y => skip (clip m n (t+1) x y))
    (fun b t => clip m n t x (s.run W m n p x (fun _ => x) (b + (t-1) * s.size W n)).out)

theorem loop_models (s : PassOps) {z i : Nat} (W m n : E) {p P x X}
    (hp : IntsOK z i p P) (hx : BusOK z i x X) (k : E)
    (hk : val z i k ≤ rounds (val z i n + 1)) :
    Models z i (ColsOK z i) (loop s W m n p x k)
      (loopB (val z i W) (val z i m) (val z i n) P X (val z i k)) := by
  let next := fun t a => seqB (passB (val z i W) (val z i m) (val z i n) P X a)
    fun y => pureB (clipB (val z i m) (t+1) X y)
  have h : Rounds (loopB (val z i W) (val z i m) (val z i n) P X) next
      (val z i (s.size W n)) := by
    refine ⟨fun _ => rfl, ?_⟩
    intro t a b
    simp only [next, seqB, pureB, Nat.add_zero, passB_size, s.val_size]
  have seed : ColsOK z i (fun _ => x) (fun _ => X) := fun _ => hx
  unfold loop
  refine scan_models h (skip_models seed) ?_ ?_
  · intro b t ht
    rw [loop_out]
    refine clip_ok m n t (Nat.le_trans ht hk) hx ?_
    have addr : val z i (b + (t-1) * s.size W n) =
        val z i b + (val z i t - 1) * passN (val z i W) (val z i n) := by
      rw [← s.val_size z i W n]; rfl
    rw [← addr]
    exact (s.models W m n hp hx seed _).out
  · intro t a A ht ha
    exact (s.models W m n hp hx ha).chain fun _ _ hy =>
      skip_models (clip_ok m n (t+1) (Nat.le_trans ht hk) hx hy)

#print axioms loop_out
#print axioms loop_models

end CCV.SolveCursor
