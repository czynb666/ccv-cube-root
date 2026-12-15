import CCV.Pressure.Schedule
import CCV.Pressure.Weights

namespace CCV.Pressure

section Run

variable {K W : Type} [DecidableEq W] (g : Ops K) (v : W → K)

theorem run_append (ps qs : List (W × W)) :
    run g v (ps ++ qs) = run g (run g v ps) qs := by simp [run, List.foldl_append]

theorem run_snoc (ps : List (W × W)) (p : W × W) :
    run g v (ps ++ [p]) = step g (run g v ps) p := by rw [run_append]; rfl

theorem run_idle (ps : List (W × W)) (i : W) (h : ∀ p ∈ ps, i ≠ p.1 ∧ i ≠ p.2) :
    run g v ps i = v i := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (by simp)
    change run g (step g v p) ps i = _
    rw [ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    simp only [step, ite_eq_right hp.1, ite_eq_right hp.2]

end Run

open Lean.Grind

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [OrderedRing K] {R : K} {g : Ops K} {v : Nat → K} {n a b : Nat}

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Transport.valid_run {W : Type} [DecidableEq W] {w : W → K} (tr : Transport R g)
    (hw : ∀ i, Valid R (w i)) (ps : List (W × W)) : ∀ i, Valid R (run g w ps i) := by
  induction ps generalizing w with
  | nil => exact hw
  | cons p ps ih =>
    apply ih (w := step g w p)
    intro i
    unfold step
    split
    · exact tr.meet (hw _) (hw _)
    · split
      · exact tr.join (hw _) (hw _)
      · exact hw _

/-- The row carries the join to the next column. Finished columns already
hold the meet bound needed for the next row. -/
private theorem line_step (h : 0 < R) (tr : Transport R g) (hv : ∀ i, Valid R (v i))
    (ha : a < n+1) (hb : b ≤ n+1) (hr : AtCell R n a 0 (v (row (n+1) a)))
    (hc : ∀ j < n+1, AtCell R n a j (v (col (n+1) j))) :
    AtCell R n a b (run g v (line (n+1) a b) (row (n+1) a)) ∧
    ∀ j < b, AtCell R n (a+1) j (run g v (line (n+1) a b) (col (n+1) j)) := by
  induction b with
  | zero => exact ⟨hr,fun j hj => by omega⟩
  | succ b ih =>
    obtain ⟨hy,old⟩ := ih (by omega)
    have hb' : b < n+1 := by omega
    have cr := col_ne_row hb' ha
    have valid := tr.valid_run hv (line (n+1) a b)
    have hx : AtCell R n a b (run g v (line (n+1) a b) (col (n+1) b)) := by
      rw [run_idle]
      · exact hc b hb'
      · intro p hp
        obtain ⟨j,hj,rfl⟩ := line_mem hp
        exact ⟨fun eq => (Nat.ne_of_lt hj) (lane_unique (by omega : j < n+1) hb' eq.symm).2, cr⟩
    rw [line, run_snoc]
    constructor
    · simp only [step, ite_eq_right cr.symm, ite_true]
      exact cell_join tr (valid _) (valid _) hx hy
    · intro j hj
      by_cases e : j = b
      · subst j
        simp only [step, ite_true]
        exact cell_meet h tr (valid _) (valid _) hx hy
      · have hj' : j < n+1 := by omega
        have ne : col (n+1) j ≠ col (n+1) b := fun eq => e (lane_unique hj' hb' eq).2
        simp only [step, ite_eq_right ne, ite_eq_right (col_ne_row hj' ha)]
        exact old j (by omega)

private theorem square_step (h : 0 < R) (tr : Transport R g) (hv : ∀ i, Valid R (v i))
    (hr : ∀ i < n+1, 2^i * v (row (n+1) i) ≤ budget R n) (ha : a ≤ n+1) :
    ∀ j < n+1, AtCell R n a j (run g v (square (n+1) a) (col (n+1) j)) := by
  induction a with
  | zero => exact fun j _ => cell_start_col h (hv _).2
  | succ a ih =>
    have ha' : a < n+1 := by omega
    have rowStart : AtCell R n a 0 (run g v (square (n+1) a) (row (n+1) a)) := by
      rw [run_idle]
      · exact cell_start_row h (hr _ ha')
      · intro p hp
        obtain ⟨i,hi,j,hj,rfl⟩ := square_mem hp
        exact ⟨(col_ne_row hj ha').symm,
          fun eq => (Nat.ne_of_lt hi) (lane_unique (by omega : i < n+1) ha' eq.symm).2⟩
    rw [square, run_append]
    exact (line_step h tr (tr.valid_run hv _) ha' (Nat.le_refl (n+1)) rowStart (ih (by omega))).2

theorem phases_bound (h : 0 < R) (tr : Transport R g) (d : Nat) :
    ∀ b < d, 2^(d-b) * run g (fun _ => R) (phases d) (col d b) ≤ budget R d := by
  induction d with
  | zero => intro b hb; omega
  | succ n ih =>
    have hv : ∀ i, Valid R (run g (fun _ => R) (phases n) i) :=
      tr.valid_run (fun _ => ⟨h,Std.IsPreorder.le_refl R⟩) _
    have hr : ∀ i < n+1, 2^i * run g (fun _ => R) (phases n) (row (n+1) i) ≤ budget R n := by
      intro i hi
      cases i with
      | zero =>
        rw [run_idle, Semiring.pow_zero, Semiring.one_mul]
        · exact budget_ge h n
        · intro p hp
          have := phases_legal n p hp
          simp only [row, lane, Bool.toNat_false, Nat.add_zero]
          omega
      | succ i =>
        have he := ih (n-1-i) (by omega)
        rw [show n-(n-1-i) = i+1 by omega] at he
        exact he
    intro b hb
    rw [phases, run_append, show n+1-b = n-b+1 by omega]
    exact cell_end_col h hb (square_step h tr hv hr (Nat.le_refl (n+1)) b hb)

theorem phases_lt_one (tr : Transport R g) {d : Nat} (hd : 0 < d)
    (lo : 12 ≤ R) (hi : R ≤ 2^(d-1)) : run g (fun _ => R) (phases d) (output d) < 1 := by
  have hx := phases_bound (show 0 < R by grind) tr d 0 hd
  rw [Nat.sub_zero] at hx
  have hu := budget_small lo hi
  rw [Nat.sub_add_cancel hd] at hu
  have p := two_pow_pos (K := K) d
  unfold output
  by_cases hc : 1 ≤ run g (fun _ => R) (phases d) (col d 0)
  · have hm := mul_le_l hc (show 0 ≤ (2 : K)^d by grind)
    rw [Semiring.mul_one] at hm
    grind
  grind

#print axioms phases_bound
#print axioms phases_lt_one

end CCV.Pressure
