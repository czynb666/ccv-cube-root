import CCV.Series.Base

namespace CCV.Series

variable {m n d i j : Nat} {A : Mat} {x u : Seq}

private theorem rs_vanish {f : Seq} (h : ∀ k, k < n → f k = 0) : rs n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rs_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n),
      Rat.add_zero]

private theorem rs_split (a b : Nat) (f : Seq) :
    rs (a+b) f = rs a f + rs b (fun k => f (a+k)) := by
  induction b with
  | zero => rw [Nat.add_zero, rs_zero, Rat.add_zero]
  | succ b ih => rw [Nat.add_succ, rs_succ, ih, rs_succ b, Rat.add_assoc]

private theorem rs_swap (m n : Nat) (f : Mat) :
    rs m (fun j => rs n (f j)) = rs n (fun k => rs m (fun j => f j k)) := by
  induction n with
  | zero => exact rs_vanish (fun _ _ => rfl)
  | succ n ih => simp only [rs_succ, rs_add, ih]

private theorem rs_mul_right (n : Nat) (a : Rat) (f : Seq) :
    rs n f * a = rs n (fun k => f k * a) := by
  rw [Rat.mul_comm, ← rs_mul]
  exact rs_congr fun _ _ => Rat.mul_comm _ _

private theorem eye_action (x : Seq) (hi : i < m) : mv m eye x i = x i := by
  unfold mv
  induction m with
  | zero => omega
  | succ m ih =>
    rw [rs_succ]
    by_cases h : i = m
    · have hz : rs m (fun j => eye i j * x j) = 0 := by
        apply rs_vanish
        intro j hj
        rw [eye, ite_eq_right (show i ≠ j by omega), Rat.zero_mul]
      rw [hz, Rat.zero_add, eye, ite_eq_left h, Rat.one_mul, h]
    · rw [ih (by omega), eye, ite_eq_right h, Rat.zero_mul, Rat.add_zero]

private theorem mm_eye (A : Mat) (i : Nat) (hj : j < m) : mm m A eye i j = A i j := by
  refine Eq.trans ?_ (eye_action (A i) hj)
  apply rs_congr
  intro k _
  rw [Rat.mul_comm]
  simp only [eye, eq_comm]

private theorem mv_mm (m : Nat) (A B : Mat) (x : Seq) (i : Nat) :
    mv m (mm m A B) x i = mv m A (mv m B x) i := by
  simp only [mv, mm, rs_mul_right, ← rs_mul, Rat.mul_assoc]
  exact rs_swap m m (fun j k => A i k * (B k j * x j))

private theorem mm_assoc (m : Nat) (A B C : Mat) (i j : Nat) :
    mm m (mm m A B) C i j = mm m A (mm m B C) i j :=
  mv_mm m A B (fun k => C k j) i

/-- Ordinary powers by successive left multiplication, independent of `dbl`. -/
def dblPower (m : Nat) (A : Mat) : Nat → Mat
  | 0 => eye
  | k+1 => mm m A (dblPower m A k)

private theorem power_add (A : Mat) (a b : Nat) (hi : i < m) (j : Nat) :
    mm m (dblPower m A a) (dblPower m A b) i j = dblPower m A (a+b) i j := by
  induction a generalizing i with
  | zero =>
    rw [Nat.zero_add, dblPower]
    exact eye_action (fun k => dblPower m A b k j) hi
  | succ a ih =>
    rw [Nat.succ_add, dblPower, dblPower, mm_assoc]
    apply rs_congr
    intro k hk
    rw [ih hk]

/-- On the finite square the two blocks are A^(2^d) and the sum of all earlier powers. -/
theorem dbl_geometric (A : Mat) (d : Nat) (hi : i < m) (hj : j < m) :
    (dbl m A d).1 i j = dblPower m A (2^d) i j ∧
    (dbl m A d).2 i j = rs (2^d) (fun k => dblPower m A k i j) := by
  induction d generalizing i j with
  | zero =>
    rw [Nat.pow_zero]
    exact ⟨(mm_eye A i hj).symm, (Rat.zero_add (eye i j)).symm⟩
  | succ d ih =>
    let P := (dbl m A d).1
    let S := (dbl m A d).2
    let t := 2^d
    rw [Nat.pow_succ, Nat.mul_two]
    constructor
    · change mm m P P i j = dblPower m A (t+t) i j
      rw [← power_add A t t hi j]
      apply rs_congr
      intro k hk
      dsimp only [P]
      rw [(ih hi hk).1, (ih hk hj).1]
    · change S i j + mm m P S i j = rs (t+t) (fun k => dblPower m A k i j)
      rw [rs_split, ← (ih hi hj).2]
      apply congrArg (S i j + ·)
      calc
        mm m P S i j = rs m (fun r => dblPower m A t i r *
            rs t (fun k => dblPower m A k r j)) := by
          apply rs_congr
          intro r hr
          dsimp only [P, S]
          rw [(ih hi hr).1, (ih hr hj).2]
        _ = rs t (fun k => mm m (dblPower m A t) (dblPower m A k) i j) := by
          simp only [mm, ← rs_mul]
          exact rs_swap m t (fun r k => dblPower m A t i r * dblPower m A k r j)
        _ = _ := rs_congr fun k _ => power_add A t k hi j

private theorem power_vanish (ht : Tri m A) (hi : i < m) (h : i < j+n) :
    dblPower m A n i j = 0 := by
  induction n generalizing i with
  | zero => exact ite_eq_right (show i ≠ j by omega)
  | succ n ih =>
    rw [dblPower]
    apply rs_vanish
    intro k hk
    by_cases hik : i ≤ k
    · rw [ht i hi k hk hik, Rat.zero_mul]
    · rw [ih hk (by omega), Rat.mul_zero]

/-- A nonzero entry of the power block must lie at least 2^d rows below its column. -/
theorem dbl_vanish (ht : Tri m A) (hi : i < m) (hj : j < m) (h : i < j+2^d) :
    (dbl m A d).1 i j = 0 :=
  (dbl_geometric A d hi hj).1.trans (power_vanish ht hi h)

private theorem mv_expand {y z : Seq} (P : Mat) (i : Nat)
    (he : ∀ k, k < m → x k = y k + z k) : mv m P x i = mv m P y i + mv m P z i := by
  unfold mv
  rw [← rs_add]
  apply rs_congr
  intro k hk
  rw [he k hk, Rat.mul_add]

private theorem mv_ma (m : Nat) (P S : Mat) (u : Seq) (i : Nat) :
    mv m (ma P S) u i = mv m P u i + mv m S u i := by
  simp only [mv, ma, Rat.add_mul, rs_add]

/-- Substituting the current identity into its own power term doubles the block length. -/
theorem dbl_invariant (he : ∀ k, k < m → x k = mv m A x k + u k) (d : Nat) (hi : i < m) :
    x i = mv m (dbl m A d).1 x i + mv m (dbl m A d).2 u i := by
  induction d generalizing i with
  | zero =>
    change x i = mv m A x i + mv m eye u i
    rw [eye_action u hi, ← he i hi]
  | succ d ih =>
    let P := (dbl m A d).1
    let S := (dbl m A d).2
    have step : mv m P x i = mv m P (mv m P x) i + mv m P (mv m S u) i :=
      mv_expand P i (fun _ hk => ih hk)
    change x i = mv m (mm m P P) x i + mv m (ma S (mm m P S)) u i
    rw [mv_ma, mv_mm, mv_mm, Rat.add_comm (mv m S u i), ← Rat.add_assoc, ← step]
    exact ih hi

theorem dbl_solve (ht : Tri m A) (hd : m ≤ 2^d)
    (he : ∀ i, i < m → x i = mv m A x i + u i) (hi : i < m) :
    mv m (dbl m A d).2 u i = x i := by
  have hz : mv m (dbl m A d).1 x i = 0 := by
    apply rs_vanish
    intro j hj
    rw [dbl_vanish (d := d) ht hi hj (by omega), Rat.zero_mul]
  exact ((dbl_invariant he d hi).trans (by rw [hz, Rat.zero_add])).symm

#print axioms dbl_geometric
#print axioms dbl_vanish
#print axioms dbl_invariant
#print axioms dbl_solve

end CCV.Series
