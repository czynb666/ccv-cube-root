import CCV.Pressure.MatrixCorrection

namespace CCV.Pressure.Matrix

open Lean.Grind
variable {W : Type} [DecidableEq W]

private theorem run_last {V : Type} (g : Ops V) (v : W → V) (ps : List (W × W)) (p : W × W) :
    run g v (ps ++ [p]) = step g (run g v ps) p := by
  simp [run, List.foldl_append]

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [OrderedRing K] {R : K}

private theorem corr_pos {c H : K} (hr : 0 < R) (hc : 0 < c) (hh : 0 < H) :
    0 < corr R c H := by
  have := pos_div OrderedRing.zero_lt_one hr
  have hu : 0 < H + 1 / R := by grind
  have := pos_div (pos_mul hc hu) hr
  exact pos_div hu (by grind)

/-- Simultaneous simulation for arbitrary positive initial coefficients.
    No restriction on the wire names, the order or the number of comparisons. -/
theorem simulate (n : Nat) (hr : 0 < R) {v : W → K} (hv : ∀ i, 0 < v i)
    (ps : List (W × W)) (i : W) :
    0 < run (corrected R) v ps i ∧
    run (boolean R) v ps i = run (corrected R) v ps i ∧
    run (ops n R) (fun j => eye n (v j)) ps i = eye n (run (corrected R) v ps i) := by
  induction ps using CCV.Model.Named.snocInduction generalizing i with
  | nil => exact ⟨hv i, rfl, rfl⟩
  | snoc ps p ih =>
    obtain ⟨hx, bx, mx⟩ := ih p.1
    obtain ⟨hy, by', my⟩ := ih p.2
    simp only [run_last, step, bx, mx, by', my]
    split
    · exact ⟨corr_pos hr (pos_div (by grind) (by grind)) (pos_div (pos_mul hx hy) (by grind)),
        (boolean_eq hr hx hy).1, meet_eye hr hx hy⟩
    · split
      · exact ⟨corr_pos hr (pos_div (by grind) (by grind)) (by grind),
          (boolean_eq hr hx hy).2, join_eye hr hx hy⟩
      · exact ih i

theorem run_boolean (h : 1 < R) (ps : List (W × W)) (i : W) :
    run (boolean R) (fun _ => R) ps i = run (corrected R) (fun _ => R) ps i := by
  have hr : 0 < R := by grind
  exact (simulate 1 hr (v := fun _ => R) (fun _ => hr) ps i).2.1

theorem run_eye (n : Nat) (h : 1 < R) (ps : List (W × W)) (i : W) :
    run (ops n R) (fun _ => eye n R) ps i = eye n (run (corrected R) (fun _ => R) ps i) := by
  have hr : 0 < R := by grind
  exact (simulate n hr (v := fun _ => R) (fun _ => hr) ps i).2.2

theorem run_top (n : Nat) (h : 1 < R) (ps : List (W × W)) (i : W) :
    run (ops n R) (fun _ => seed R (eye n 1)) ps i = eye n (run (corrected R) (fun _ => R) ps i) := by
  rw [seed_top, run_eye n h]

#print axioms simulate
#print axioms run_boolean
#print axioms run_eye
#print axioms run_top

end CCV.Pressure.Matrix
