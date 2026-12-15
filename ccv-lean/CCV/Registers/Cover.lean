import CCV.Registers.Rules
import CCV.Series.Dense

namespace CCV.Registers

open CCV.Series CCV.Replay

variable {d n w : Nat} {s t u : Bank d} {j : Fin d} {x y : Arg d}

theorem put_again (s : Bank d) (j : Fin d) (a b : Nat) : put (put s j a) j b = put s j b := by
  funext i
  by_cases h : i = j <;> simp [put, h]

theorem Arg.val_put (h : x ≠ .reg j) (n : Nat) (s : Bank d) (a : Nat) :
    x.val n (put s j a) = x.val n s := by cases x <;> simp_all [Arg.val, put]

def Stmt.cover (j : Fin d) (x : Arg d) : Stmt d :=
  .seq (.add j .zero .zero true) (.loop (.reg j) x (.add j (.reg j) (.reg j) false))

theorem Runs.cover (hj : x ≠ .reg j) (hw : 2^rounds (x.val n s) < 2^w) :
    Runs n w (.cover j x) s (put s j (2^rounds (x.val n s))) := by
  let m := x.val n s
  suffices ∀ k h, h+k = rounds m → Runs n w (.loop (.reg j) x (.add j (.reg j) (.reg j) false))
      (put s j (2^h)) (put s j (2^rounds m)) from
    .seq (.add (Nat.lt_of_le_of_lt (Nat.two_pow_pos _) hw)) (this _ 0 (Nat.zero_add _))
  intro k
  induction k with
  | zero =>
    intro h e
    rw [show h = rounds m from e]
    exact .stop (by rw [Arg.val, put_at, Arg.val_put hj]; exact rounds_cover m)
  | succ k ih =>
    intro h e
    have lt : 2^h < m := Nat.lt_of_not_ge (fun le => by
      have := (rounds_spec m h).mpr le
      omega)
    have fit : 2^(h+1) < 2^w := Nat.lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide) (show h+1 ≤ rounds m by omega)) hw
    refine .more (by rw [Arg.val, put_at, Arg.val_put hj]; exact lt) ?_ (ih (h+1) (by omega))
    have eq : put s j (2^h) j + put s j (2^h) j = 2^(h+1) := by rw [put_at, Nat.pow_succ, Nat.mul_two]
    have step : Runs n w (.add j (.reg j) (.reg j) false) (put s j (2^h))
        (put (put s j (2^h)) j (put s j (2^h) j + put s j (2^h) j)) := .add (by
      change put s j (2^h) j + put s j (2^h) j < 2^w
      rwa [eq])
    rwa [eq, put_again] at step

theorem rounds_le (n : Nat) : rounds n ≤ sizeBits n :=
  (rounds_spec n _).mpr (Nat.le_trans (by omega : n ≤ n+2) (Nat.le_of_lt Nat.lt_log2_self))

theorem Yields.more {a : Stmt d} {k : Query d} {g : Gate} (h : x.val n s < y.val n s)
    (body : Runs n w a s t) (tail : Yields n w (.pre (.loop x y a) k) t g) :
    Yields n w (.pre (.loop x y a) k) s g := by
  cases tail with
  | pre loop out => exact .pre (.more h body loop) out

#print axioms Runs.cover
#print axioms Yields.more

end CCV.Registers
