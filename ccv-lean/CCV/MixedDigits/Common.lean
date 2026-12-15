import CCV.MixedDigits.Base

namespace CCV.MixedDigits.Term
open MixedCoefficients
variable {n j h H : Nat} {x : Term n}

theorem Valid.mono (hx : Valid j h x) (hle : h ≤ H) : Valid j H x := by
  induction hx generalizing H with
  | zero => exact .zero
  | one => exact .one
  | dim => exact .dim
  | scale => exact .scale
  | neg _ ih => cases H with
    | zero => omega
    | succ => exact .neg (ih (by omega))
  | inv _ hp ih => cases H with
    | zero => omega
    | succ => exact .inv (ih (by omega)) hp
  | add _ _ ih ik => cases H with
    | zero => omega
    | succ => exact .add (ih (by omega)) (ik (by omega))
  | mul _ _ ih ik => cases H with
    | zero => omega
    | succ => exact .mul (ih (by omega)) (ik (by omega))
  | sum _ ih => cases H with
    | zero => omega
    | succ => exact .sum (fun i => ih i (by omega))

theorem eval_two (n j : Nat) : (two (n := n)).eval j = ftwo := rfl
theorem eval_half (n j : Nat) : (half (n := n)).eval j = fhalf := rfl
theorem eval_sigma (n j : Nat) : (sigma (n := n)).eval j = fsigma n := rfl
theorem eval_normal (j : Nat) (a i : Fin n) : (normal a i).eval j = fnormal a i := by
  by_cases he : i = a <;> simp only [normal, fnormal, fspike, he, ite_true, ite_false] <;> rfl
theorem eval_dot (j : Nat) (x y : Fin n → Term n) :
    (dot x y).eval j = fdot (fun i => (x i).eval j) (fun i => (y i).eval j) := rfl

theorem valid_two (n j : Nat) : Valid j 1 (two (n := n)) := .add .one .one
theorem valid_half (n j : Nat) : Valid j 3 (half (n := n)) :=
  .mul .one (.inv (valid_two n j) (by rw [eval_two]; decide))

private theorem diff_pos (hn : 3 ≤ n) (j : Nat) :
    0 < ((sub dim one : Term n).eval j).num := by
  change 0 < (fsub (fnat n) fone).num
  simp [fsub, fadd, fnat, fone, fneg]; omega

theorem sigma_pos (hn : 3 ≤ n) : 0 < (fsigma n).num :=
  (good_sigma n).num_pos (Four.sigma_pos (by omega))

theorem valid_sigma (hn : 3 ≤ n) (j : Nat) : Valid j 5 (sigma (n := n)) := by
  refine .mul .dim (.inv (.mul ((valid_two n j).mono (by decide)) (.add .dim (.neg .one))) ?_)
  rw [eval, eval_two]
  exact Int.mul_pos (by decide : 0 < ftwo.num) (diff_pos hn j)

theorem valid_normal (j : Nat) (a i : Fin n) : Valid j 4 (normal a i) := by
  refine .add ?_ (.neg (.mul .one (.inv .dim ?_)))
  · split <;> first | exact .one | exact .zero
  · change 0 < (n : Int)
    have := a.isLt
    omega

theorem valid_dot {x y : Fin n → Term n} (hn : 3 ≤ n) (hx : ∀ i, Valid j h (x i))
    (hy : ∀ i, Valid j h (y i)) : Valid j (h+5) (dot x y) := by
  exact .mul (.mul .dim (.inv (.add .dim (.neg .one)) (diff_pos hn j)))
    (.sum fun i => .mul ((hx i).mono (by omega)) ((hy i).mono (by omega)))

#print axioms valid_sigma
#print axioms valid_dot

end CCV.MixedDigits.Term
