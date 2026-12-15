import CCV.Registers.Cover
import CCV.Sharing.Cursor

namespace CCV.Registers

open CCV.Sharing

variable {d n w : Nat} {s : Bank d} {j t : Fin d} {x : Arg d}

theorem swap_put (hne : j ≠ t) (s : Bank d) (a b : Nat) :
    put (put s j a) t b = put (put s t b) j a := by
  funext i
  by_cases e : i = j <;> simp [put, e, hne]

def Stmt.slotsOf (j t : Fin d) (x : Arg d) : Stmt d :=
  .seq (.set t x) (.seq (.add j .zero .zero true) (.down t (.add j (.reg j) (.reg j) true)))

private theorem slots_le {a b : Nat} (h : a ≤ b) : slots a ≤ slots b :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h)) _

/-- Use `s := s+s+1` instead of storing `2^(h+1)` before a decrement.
    The counter and result are the only writes. -/
theorem Runs.slotsOf (hne : j ≠ t) (hx : x.val n s < 2^w) (hw : slots (x.val n s) < 2^w) :
    Runs n w (.slotsOf j t x) s (put (put s t 0) j (slots (x.val n s))) := by
  let h := x.val n s
  have one : 1 < 2^w := Nat.lt_of_le_of_lt (slots_pos _) hw
  refine .seq (.set t hx) (.seq (.add one) ?_)
  let A := fun i => put (put s t i) j (slots (h-i))
  have loop : Runs n w (.down t (.add j (.reg j) (.reg j) true)) (A h) (A 0) := by
    refine Runs.down t A (fun i _ => by simp [A, hne.symm]) ?_
    intro i hi
    have val : put (A (i+1)) t i j = slots (h-(i+1)) := by simp [A, hne]
    have e : slots (h-(i+1)) + slots (h-(i+1)) + 1 = slots (h-i) := by
      rw [← slots_step, show h-(i+1)+1 = h-i by omega]
    have step : Runs n w (.add j (.reg j) (.reg j) true) (put (A (i+1)) t i)
        (put (put (A (i+1)) t i) j (slots (h-i))) := by
      have fit : slots (h-i) < 2^w := Nat.lt_of_le_of_lt (slots_le (Nat.sub_le h i)) hw
      rw [← e, ← val] at fit ⊢
      exact .add fit
    refine step.trans_eq ?_
    unfold A
    rw [swap_put hne, put_again, put_again]
  rw [show A h = put (put s t h) j 1 by simp [A, slots]] at loop
  exact loop

#print axioms Runs.slotsOf

end CCV.Registers
