import CCV.BuildCursor.Post
import CCV.IndexExpr.Subst

namespace CCV.BuildCursor.Post
open IndexExpr Registers

variable {v : Nat}

/-- Count nonempty prefixes with no positive entry. The inner sum binds the
    candidate at zero, keeping the outer prefix index in slot one. -/
def findBounded (n : Expr v) (p : Expr (v+1)) : Expr v :=
  .sum n (.iteLt 0 (.sum (.var 0 + 1) (p.rename (Expr.extendVar Fin.succ))) 0 1)

private def skipped (f : Nat → Nat) (n : Nat) : Nat :=
  total (fun i => if 0 < total f (i+1) then 0 else 1) n

private theorem eval_findBounded (n : Expr v) (p : Expr (v+1)) (z : Nat) (s : Bank v) :
    (findBounded n p).eval z s = skipped (fun k => p.eval z (push k s)) (n.eval z s) := by
  have e (i k : Nat) : (p.rename (Expr.extendVar Fin.succ)).eval z (push k (push i s)) =
      p.eval z (push k s) := by
    apply Expr.eval_rename
    intro j
    cases j using Fin.cases <;> rfl
  change total (fun i => if 0 < total (fun k =>
    (p.rename (Expr.extendVar Fin.succ)).eval z (push k (push i s))) (i+1) then 0 else 1)
    (n.eval z s) = _
  simp only [e, skipped]

private theorem skipped_cases (f : Nat → Nat) (n : Nat) :
    (total f n = 0 ∧ skipped f n = n ∧ ∀ i, i < n → f i = 0) ∨
    (0 < total f n ∧ skipped f n < n ∧ 0 < f (skipped f n) ∧
      ∀ i, i < skipped f n → f i = 0) := by
  induction n with
  | zero => exact .inl ⟨rfl, rfl, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    have step : skipped f (n+1) = skipped f n + (if 0 < total f (n+1) then 0 else 1) := rfl
    rw [step, total]
    rcases ih with ⟨hs, he, hz⟩ | ⟨hs, hl, hp, hz⟩
    · rw [he]
      by_cases h : 0 < f n
      · rw [ite_eq_left (by omega), Nat.add_zero]
        exact .inr ⟨by omega, Nat.lt_succ_self n, h, hz⟩
      · rw [ite_eq_right (by omega)]
        refine .inl ⟨by omega, rfl, ?_⟩
        intro i hi
        by_cases hi' : i = n
        · rw [hi']; omega
        · exact hz i (by omega)
    · rw [ite_eq_left (by omega), Nat.add_zero]
      exact .inr ⟨by omega, by omega, hp, hz⟩

theorem findBounded_spec (n : Expr v) (p : Expr (v+1)) (z : Nat) (s : Bank v)
    (h : ∃ i, i < n.eval z s ∧ 0 < p.eval z (push i s)) :
    let m := (findBounded n p).eval z s
    m < n.eval z s ∧ 0 < p.eval z (push m s) ∧ ∀ i, i < m → p.eval z (push i s) = 0 := by
  rw [eval_findBounded]
  rcases skipped_cases (fun i => p.eval z (push i s)) (n.eval z s) with ⟨_, _, hz⟩ | ⟨_, hs⟩
  · obtain ⟨i, hi, hp⟩ := h
    exact False.elim (Nat.ne_of_gt hp (hz i hi))
  · exact hs

theorem findBounded_of_none (n : Expr v) (p : Expr (v+1)) (z : Nat) (s : Bank v)
    (h : ∀ i, i < n.eval z s → p.eval z (push i s) = 0) :
    (findBounded n p).eval z s = n.eval z s := by
  rw [eval_findBounded]
  rcases skipped_cases (fun i => p.eval z (push i s)) (n.eval z s) with ⟨_, he, _⟩ | ⟨_, hl, hp, _⟩
  · exact he
  · exact False.elim (Nat.ne_of_gt hp (h _ hl))

private def keepEq (x y b : Expr v) : Expr v :=
  .iteLt x y 0 (.iteLt y x 0 b)

private theorem eval_keepEq (x y b : Expr v) (z : Nat) (s : Bank v) :
    (keepEq x y b).eval z s = if x.eval z s = y.eval z s then b.eval z s else 0 := by
  change (if x.eval z s < y.eval z s then 0 else
    if y.eval z s < x.eval z s then 0 else b.eval z s) = _
  by_cases h : x.eval z s = y.eval z s
  · simp [h]
  · rw [ite_eq_right h]
    split
    · rfl
    · rw [ite_eq_left (by omega)]

private theorem keepEq_pos (x y b : Expr v) (z : Nat) (s : Bank v) :
    0 < (keepEq x y b).eval z s ↔ x.eval z s = y.eval z s ∧ 0 < b.eval z s := by
  rw [eval_keepEq]
  split <;> simp [*]

private theorem keepLe_pos (x y b : Expr v) (z : Nat) (s : Bank v) :
    0 < (Expr.iteLt y x 0 b).eval z s ↔ x.eval z s ≤ y.eval z s ∧ 0 < b.eval z s := by
  change 0 < (if y.eval z s < x.eval z s then 0 else b.eval z s) ↔ _
  by_cases h : y.eval z s < x.eval z s
  · simp [h, Nat.not_le_of_lt h]
  · simp [h, Nat.le_of_not_lt h]

def rankExpr (T u a : Expr v) : Expr v :=
  let k : Expr (v+1) := .var 0
  .sum T (keepEq k k.top ((a.wk + 2*u.wk - 1) / (2*k))) + u.log

theorem eval_rankExpr (T u a : Expr v) (z : Nat) (s : Bank v) :
    (rankExpr T u a).eval z s = rank (T.eval z s) (u.eval z s) (a.eval z s) := by
  let k : Expr (v+1) := .var 0
  have term (i : Nat) :
      (keepEq k k.top ((a.wk + 2*u.wk - 1) / (2*k))).eval z (push i s) =
        if i = 2^i.log2 then (a.eval z s + 2*u.eval z s - 1) / (2*i) else 0 := by
    rw [eval_keepEq]
    change (if i = 2^i.log2 then
      (a.wk.eval z (push i s) + 2*u.wk.eval z (push i s) - 1) / (2*i) else 0) = _
    rw [Expr.eval_wk, Expr.eval_wk]
    rfl
  exact congrArg (fun f => total f (T.eval z s) + (u.eval z s).log2) (funext term)

private def hitTest (T j u a : Expr v) : Expr v :=
  keepEq u u.top (keepEq (a % (2*u)) 0
    (.iteLt T (a + 2*u) 0 (keepEq (rankExpr T u a) j 1)))

private theorem hitTest_pos (T j u a : Expr v) (z : Nat) (s : Bank v) :
    0 < (hitTest T j u a).eval z s ↔ Hit (T.eval z s) (j.eval z s) (u.eval z s) (a.eval z s) := by
  rw [hitTest, keepEq_pos, keepEq_pos, keepLe_pos, keepEq_pos, eval_rankExpr]
  constructor
  · rintro ⟨hu, ha, ht, hr, _⟩
    exact ⟨hu, ha, ht, hr⟩
  · rintro ⟨hu, ha, ht, hr⟩
    exact ⟨hu, ha, ht, hr, Nat.zero_lt_one⟩

private theorem packed_hit {T j u a : Nat} (h : Hit T j u a) :
    ∃ i, i < T*T ∧ Hit T j (i/T) (i%T) := by
  have pos : 0 < u := by rw [h.1]; exact Nat.two_pow_pos _
  have le := h.2.2.1
  have hu : u < T := by omega
  have ha : a < T := by omega
  refine ⟨u*T + a, ?_, ?_⟩
  · have lt := Nat.mul_le_mul_right T hu
    rw [Nat.succ_mul] at lt
    omega
  · rwa [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt ha),
      Nat.div_eq_of_lt ha, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

private def candidate (T j : Expr v) : Expr (v+1) :=
  let i : Expr (v+1) := .var 0
  hitTest T.wk j.wk (i / T.wk) (i % T.wk)

private theorem candidate_pos (T j : Expr v) (z : Nat) (s : Bank v) (i : Nat) :
    0 < (candidate T j).eval z (push i s) ↔
      Hit (T.eval z s) (j.eval z s) (i / T.eval z s) (i % T.eval z s) := by
  unfold candidate
  rw [hitTest_pos]
  change Hit (T.wk.eval z (push i s)) (j.wk.eval z (push i s))
    (i / T.wk.eval z (push i s)) (i % T.wk.eval z (push i s)) ↔ _
  rw [Expr.eval_wk, Expr.eval_wk]
  rfl

-- Both projections use the same least packed index, even with multiple hits.
private def packed (T j : Expr v) : Expr v := findBounded (T*T) (candidate T j)

def half (T j : Expr v) : Expr v := packed T j / T
def first (T j : Expr v) : Expr v := packed T j % T

theorem locate (T j : Expr v) (z : Nat) (s : Bank v)
    (h : ∃ u a, Hit (T.eval z s) (j.eval z s) u a) :
    Hit (T.eval z s) (j.eval z s) ((half T j).eval z s) ((first T j).eval z s) := by
  obtain ⟨u, a, hit⟩ := h
  obtain ⟨i, hi, hp⟩ := packed_hit hit
  have found := findBounded_spec (T*T) (candidate T j) z s
    ⟨i, hi, (candidate_pos T j z s i).mpr hp⟩
  exact (candidate_pos T j z s _).mp found.2.1

-- Candidates 2, 3 and 4 all have weight 5, read from the outer environment.
example : (findBounded (.var 0) (.iteLt (.var 0) .param 0 (.var 1)) : Expr 1).eval
    2 (fun _ => 5) = 2 := by decide +kernel
example : (findBounded 3 0 : Expr 0).eval 0 Fin.elim0 = 3 := by decide +kernel
example : (half 4 1 : Expr 0).eval 0 Fin.elim0 = 1 ∧
    (first 4 1 : Expr 0).eval 0 Fin.elim0 = 2 := by decide +kernel

#print axioms findBounded_spec
#print axioms findBounded_of_none
#print axioms eval_rankExpr
#print axioms locate

end CCV.BuildCursor.Post
