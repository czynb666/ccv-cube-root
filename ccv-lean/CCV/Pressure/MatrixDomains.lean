import CCV.Pressure.MatrixRun

namespace CCV.Pressure.Matrix

open Lean.Grind
variable {K : Type} [Field K] {n : Nat}

/-- Check the actual inverse equations at each use of the total operation `inv`. -/
def HasInv (A : Diag n K) : Prop :=
  mul A.entry (inv A).entry = (eye n (1 : K)).entry ∧
  mul (inv A).entry A.entry = (eye n (1 : K)).entry

def RawDomain (A B : Diag n K) : Prop :=
  HasInv A ∧ HasInv B ∧ HasInv (add (inv A) (inv B))

def CorrectionDomain (R : K) (f : Diag n K → Diag n K → Diag n K) (A B : Diag n K) : Prop :=
  let I := eye n (1 : K)
  let U := add (f A B) (scale R⁻¹ I)
  HasInv (add (f I I) I) ∧ HasInv U ∧ HasInv (add (inv U) (scale R⁻¹ (lc f)))

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {R x y : K}

theorem hasInv_eye (hx : 0 < x) : HasInv (eye n x) :=
  inv_correct _ (fun i => by rw [eye_entry]; grind)

private theorem raw_domain (hx : 0 < x) (hy : 0 < y) : RawDomain (eye n x) (eye n y) := by
  refine ⟨hasInv_eye hx, hasInv_eye hy, ?_⟩
  have := pos_inv hx
  have := pos_inv hy
  rw [inv_eye, inv_eye, add_eye]
  exact hasInv_eye (by grind)

private theorem correction_domain {u H c : K} (hr : 0 < R) (hu : 0 < u) (hh : 0 < H) (hc : 0 < c)
    {f : Diag n K → Diag n K → Diag n K} {A B : Diag n K}
    (hunit : f (eye n 1) (eye n 1) = eye n u) (hraw : f A B = eye n H) (hlc : lc f = eye n c) :
    CorrectionDomain R f A B := by
  have hv : 0 < H + R⁻¹ * 1 := by have := pos_inv hr; grind
  have := pos_mul (pos_inv hr) hc
  have := pos_inv hv
  simp only [CorrectionDomain, hunit, hraw, hlc, scale_eye, add_eye, inv_eye]
  exact ⟨hasInv_eye (by grind), hasInv_eye hv, hasInv_eye (by grind)⟩

/-- After any prefix, either output of any next pair, the static local
    normalizations and either form of readout on wire `i` use genuine inverses. -/
theorem inverse_domains {W : Type} [DecidableEq W] (n : Nat) (hr : 0 < R)
    {v : W → K} (hv : ∀ i, 0 < v i) (ps : List (W × W)) (i j : W) :
    let w := run (ops n R) (fun k => eye n (v k)) ps
    let I := eye n (1 : K)
    RawDomain (w i) (w j) ∧ RawDomain I I ∧
    CorrectionDomain R raw.meet (w i) (w j) ∧ CorrectionDomain R raw.join (w i) (w j) ∧
    HasInv (add I (inv (w i))) ∧ HasInv (add I (w i)) := by
  obtain ⟨hx, _, ex⟩ := simulate n hr hv ps i
  obtain ⟨hy, _, ey⟩ := simulate n hr hv ps j
  have h : (0 : K) < 1 := by grind
  have := pos_inv hx
  simp only [ex, ey, inv_eye, add_eye]
  exact ⟨raw_domain hx hy, raw_domain h h,
    correction_domain hr (pos_div (pos_mul h h) (by grind)) (pos_div (pos_mul hx hy) (by grind))
      (pos_div h (by grind)) (raw_meet_eye h h) (raw_meet_eye hx hy) lc_meet,
    correction_domain hr (by grind) (by grind) (pos_div (by grind) (by grind))
      (raw_join_eye 1 1) (raw_join_eye _ _) lc_join,
    hasInv_eye (by grind), hasInv_eye (by grind)⟩

#print axioms inverse_domains

end CCV.Pressure.Matrix
