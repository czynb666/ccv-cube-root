import CCV.Pressure.MatrixDomains
import CCV.Pressure.MatrixReadout
import CCV.Model.Plane

namespace CCV.Pressure.Matrix

open Lean.Grind
variable {W : Type} [DecidableEq W] {K : Type} [Field K]

def plane (N : Nat) : Ops (Model.Plane N) := ⟨Model.Plane.meet, Model.Plane.join⟩

theorem all_top (N : Nat) (ps : List (W × W)) :
    run (plane N) (fun _ => .top) ps = fun _ => .top := by
  induction ps using Model.Named.snocInduction with
  | nil => rfl
  | snoc ps p ih =>
    unfold run at ih ⊢
    rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    funext i
    simp [step, plane, Model.Plane.meet, Model.Plane.join]

def BooleanFailure [LE K] [LT K] (x : K) : Prop :=
  0 < x ∧ x < 1 ∧ decode x < 1 / 2 ∧ ¬ Within (decode x) 1

/-- The matrix size and the number of probes need not be linked. In the
    plane representation the ambient dimension is `2^N`. -/
def PlaneFailure [LE K] [LT K] {n : Nat} (A : Diag n K) : Prop :=
  ∃ x : K, 0 < x ∧ x < 1 ∧ A = eye n x ∧ readout A = eye n (decode x) ∧
    decode x < 1 / 2 ∧ ∀ {N : Nat}, 0 < N → ∀ P Q : Fin N → Probe n K, ¬ TopTest P Q A

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {R : K}

theorem boolean_failure (h : 1 < R) (ps : List (W × W)) (i : W)
    (hu : run (corrected R) (fun _ => R) ps i < 1) :
    BooleanFailure (run (boolean R) (fun _ => R) ps i) := by
  have hr : 0 < R := by grind
  obtain ⟨hx, bx, _⟩ := simulate 1 hr (v := fun _ => R) (fun _ => hr) ps i
  rw [bx]
  exact ⟨hx, hu, decode_lt_half hx hu, decode_failure hx hu⟩

theorem plane_failure (n : Nat) (h : 1 < R) (ps : List (W × W)) (i : W)
    (hu : run (corrected R) (fun _ => R) ps i < 1) :
    PlaneFailure (run (ops n R) (fun _ => eye n R) ps i) := by
  have hr : 0 < R := by grind
  obtain ⟨hx, _, mx⟩ := simulate n hr (v := fun _ => R) (fun _ => hr) ps i
  rw [mx]
  exact ⟨_, hx, hu, rfl, readout_eye _, decode_lt_half hx hu,
    fun hN P Q => top_failure hN P Q hx hu⟩

theorem failure (h : 1 < R) (ps : List (W × W)) (i : W)
    (hu : run (corrected R) (fun _ => R) ps i < 1) :
    BooleanFailure (run (boolean R) (fun _ => R) ps i) ∧
    ∀ n, PlaneFailure (run (ops n R) (fun _ => seed R (eye n 1)) ps i) := by
  refine ⟨boolean_failure h ps i hu, fun n => ?_⟩
  rw [seed_top]
  exact plane_failure n h ps i hu

theorem signature_failure {N : Nat} (hN : 0 < N) (h : 1 < R) (ps : List (W × W)) (i : W)
    (hu : run (corrected R) (fun _ => R) ps i < 1) :
    run (plane N) (fun _ => .top) ps i = .top ∧
    ∀ P Q : Fin N → Probe (2^N) K,
      ¬ TopTest P Q (run (ops (2^N) R) (fun _ => seed R (eye (2^N) 1)) ps i) := by
  obtain ⟨_, _, _, _, _, _, reject⟩ := (failure h ps i hu).2 (2^N)
  exact ⟨congrFun (all_top N ps) i, reject hN⟩

#print axioms all_top
#print axioms boolean_failure
#print axioms plane_failure
#print axioms failure
#print axioms signature_failure

end CCV.Pressure.Matrix
