import CCV.Pressure.Statement

namespace CCV.Pressure

theorem sum_of_squares (d : Nat) : 6 * squares d = d * (d+1) * (2*d+1) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [squares_succ, Nat.mul_add, ih]; grind

theorem squares_bounds (d : Nat) : d^3 ≤ 3 * squares d ∧ squares d ≤ d^3 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [squares_succ, show (d+1)^3 = d^3 + 3*d^2 + 3*d + 1 by grind,
      show (d+1)^2 = d^2 + 2*d + 1 by grind]
    omega

variable {d b c t : Nat}

theorem size_bounds (hd : 2 ≤ d) : d^3 ≤ 3 * size d ∧ size d ≤ 3 * d^3 := by
  have h := squares_bounds d
  have p := Nat.pow_le_pow_left hd 3
  unfold size
  omega

theorem size_lt (hd : 2 ≤ d) : size d < (3 * (d-1))^3 := by
  have upper := (size_bounds hd).2
  have h := Nat.pow_le_pow_left (show d ≤ 2 * (d-1) by omega) 3
  have hp : 0 < (d-1)^3 := Nat.pow_pos (by omega)
  rw [Nat.mul_pow] at h ⊢
  omega

open Lean.Grind

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [OrderedRing K] {R F : K}

/-- Success on this one true port by at least one of the specified tests.
The extra raw threshold on the corrected Boolean quantity is allowed too. -/
def Passes (d : Nat) (R : K) : Prop :=
  1 < exactValue d (scalar R) R ∨
  1 < exactValue d (Matrix.boolean R) R ∨
  Matrix.Within (decode (exactValue d (Matrix.boolean R) R)) 1 ∨
  ∃ N : Nat, 0 < N ∧ ∃ P Q : Fin N → Matrix.Probe (2^N) K,
    Matrix.TopTest P Q (planeValue d (2^N) R)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
private theorem constant_run {W : Type} [DecidableEq W] (g : Ops K)
    (hm : g.meet 1 1 = 1) (hj : g.join 1 1 = 1) (ps : List (W × W)) :
    run g (fun _ => 1) ps = fun _ => 1 := by
  induction ps using Model.Named.snocInduction with
  | nil => rfl
  | snoc ps p ih => rw [run_snoc, ih]; funext i; simp [step, hm, hj]

theorem unit_failure (d : Nat) : ¬ Passes d (1 : K) := by
  have h : (0 : K) < 1 := by grind
  have hs : exactValue d (scalar (1 : K)) 1 = 1 :=
    congrFun (constant_run _ (by simp only [scalar]; grind) (by simp only [scalar]; grind)
      (network d)) (target d)
  have hc : exactValue d (corrected (1 : K)) 1 = 1 :=
    congrFun (constant_run _ (by simp only [corrected, corr]; grind)
      (by simp only [corrected, corr]; grind) (network d)) (target d)
  have sim (n : Nat) := Matrix.simulate n h (v := fun _ => (1 : K)) (fun _ => h)
    (network d) (target d)
  have hb : exactValue d (Matrix.boolean (1 : K)) 1 = 1 := (sim 1).2.1.trans hc
  have gap : ¬ Matrix.Within (decode (1 : K)) 1 := by
    intro eq
    have he := eq.2
    unfold decode at he
    grind
  unfold Passes
  rw [hs,hb]
  rintro (hu | hu | hu | ⟨N,hN,P,Q,ht⟩)
  · exact Std.lt_irrefl hu
  · exact Std.lt_irrefl hu
  · exact gap hu
  · have hm : planeValue d (2^N) (1 : K) = Matrix.eye (2^N) 1 := by
      rw [planeValue, Matrix.seed_top]
      exact (sim (2^N)).2.2.trans (congrArg (Matrix.eye _) hc)
    have he := (ht ⟨0,hN⟩).1
    rw [hm, Matrix.readout_eye, Matrix.Probe.ell_eye, Matrix.Probe.ell_eye] at he
    exact gap he

theorem necessary_scale (hd : 2 ≤ d) (hr : 1 ≤ R) (ok : Passes d R) : 2^(d-1) < R := by
  by_cases h : R = 1
  · subst R; exact False.elim (unit_failure d ok)
  apply Std.not_le.mp
  intro cap
  obtain ⟨⟨_,hx⟩,⟨_,hy,_,hz⟩,hm⟩ := exact_failure hd (show 1 < R by grind) cap
  rcases ok with ok | ok | ok | ⟨N,hN,P,Q,ok⟩
  · exact Std.not_le.mpr ok (Std.le_of_lt hx)
  · exact Std.not_le.mpr ok (Std.le_of_lt hy)
  · exact hz ok
  · obtain ⟨_,_,_,_,_,_,reject⟩ := hm (2^N)
    exact reject hN P Q ok

/-- The exponent `m` witnesses the real-logarithm lower bound without
requiring an exponential or logarithm operation on the ambient field. -/
theorem log_pressure (hd : 2 ≤ d) (hr : 1 ≤ R) (ok : Passes d R) :
    ∃ m : Nat, size d < (3*m)^3 ∧ (2 : K)^m < R :=
  ⟨d-1,size_lt hd,necessary_scale hd hr ok⟩

theorem bit_pressure (hd : 2 ≤ d) (hr : 1 ≤ R) (ok : Passes d R) (cap : R ≤ 2^b) :
    d ≤ b ∧ size d ≤ 3 * b^3 := by
  have h : d ≤ b := by
    by_cases h : b ≤ d-1
    · have p := two_pow_mono (K := K) h
      exact False.elim (Std.not_le.mpr (necessary_scale hd hr ok) (Std.le_trans cap p))
    omega
  exact ⟨h,Nat.le_trans (size_bounds hd).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))⟩

theorem scale_growth (r : Nat → K) (initial : r 0 = 1) (hf : 0 ≤ F) (cap : F ≤ 2^c)
    (stepBound : ∀ i < t, r (i+1) ≤ F * r i) : r t ≤ 2^(c*t) := by
  induction t with
  | zero => rw [initial, Nat.mul_zero, Semiring.pow_zero]; exact Std.le_refl _
  | succ t ih =>
    have h := mul_le_l (ih (fun i hi => stepBound i (by omega))) hf
    have p := mul_le_r cap (Std.le_of_lt (two_pow_pos (K := K) (c*t)))
    rw [Nat.mul_succ, Nat.add_comm (c*t) c, Semiring.pow_add]
    exact Std.le_trans (stepBound t (by omega)) (Std.le_trans h p)

/-- Only scale-increase stages of these common-scale representations are counted. -/
theorem stage_pressure (hd : 2 ≤ d) (r : Nat → K) (initial : r 0 = 1)
    (hf : 0 ≤ F) (cap : F ≤ 2^c) (stepBound : ∀ i < t, r (i+1) ≤ F * r i)
    (hr : 1 ≤ r t) (ok : Passes d (r t)) : d ≤ c*t ∧ size d ≤ 3 * (c*t)^3 :=
  bit_pressure hd hr ok (scale_growth r initial hf cap stepBound)

theorem nine_eighths_pressure (hd : 2 ≤ d) (r : Nat → K) (initial : r 0 = 1)
    (stepBound : ∀ i < t, r (i+1) ≤ (9/8) * r i)
    (hr : 1 ≤ r t) (ok : Passes d (r t)) : d ≤ t ∧ size d ≤ 3 * t^3 := by
  have hf : (0 : K) ≤ 9/8 := Std.le_of_lt (pos_div (by grind) (by grind))
  have cap : (9/8 : K) ≤ 2^(1 : Nat) := by rw [div_le (by grind)]; grind
  simpa only [Nat.one_mul] using stage_pressure hd r initial hf cap stepBound hr ok

attribute [local instance] Semiring.natCast

theorem nat_le_pow_two (n : Nat) : (NatCast.natCast n : K) ≤ 2^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih =>
    have := two_pow_ge_one (K := K) n
    rw [Semiring.pow_succ]
    grind

/-- In particular any fixed finite factor in an Archimedean ordered field
has a single constant that works for all dimensions and all stage schedules. -/
theorem fixed_factor_pressure (hf : 0 ≤ F) (finite : ∃ m : Nat, F ≤ NatCast.natCast m) :
    ∃ C : Nat, 0 < C ∧ ∀ (d t : Nat) (r : Nat → K), 2 ≤ d → r 0 = 1 →
      (∀ i < t, r (i+1) ≤ F * r i) → 1 ≤ r t → Passes d (r t) → size d ≤ C * t^3 := by
  obtain ⟨m,hm⟩ := finite
  have cap := Std.le_trans (Std.le_trans hm (nat_le_pow_two m))
    (two_pow_mono (Nat.le_succ m))
  refine ⟨3 * (m+1)^3,Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _)),?_⟩
  intro d t r hd initial bound hr ok
  have hs := (stage_pressure hd r initial hf cap bound hr ok).2
  rwa [Nat.mul_pow, ← Nat.mul_assoc] at hs

#print axioms sum_of_squares
#print axioms size_bounds
#print axioms unit_failure
#print axioms necessary_scale
#print axioms log_pressure
#print axioms stage_pressure
#print axioms nine_eighths_pressure
#print axioms fixed_factor_pressure

end CCV.Pressure
