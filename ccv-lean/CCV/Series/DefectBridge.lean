import CCV.Series.RatioBridge
import CCV.Defect.FromRatio
import CCV.Defect.Run

namespace CCV.Series

def layout (G : Defect.Net) := importRows (Defect.shapes G)

def integerPoly (G : Defect.Net) (m B : Nat) (q : Seq) : Seq :=
  let u := ievaluate B m (layout G) (weightCodes B q)
  fun i => decode (outputScale B m) (u i)

variable {G : Defect.Net} {m B i : Nat} {q q' y z : Seq}

theorem layout_topo (hg : Defect.Ordered G m) : Topo m (layout G) := by
  rw [topo_ratio, layout, rows_roundtrip]
  exact hg.topo

theorem stage_quantized (G : Defect.Net) (m B : Nat) (y : Seq) :
    Quantized B m (layout G) (Defect.weights G B y) := by
  intro i _ _ _ _
  unfold Defect.weights
  cases G i with
  | src _ | recip _ => exact grid_zero _
  | avg _ _ _ => exact Defect.quant_den_dvd _ _

theorem stage_weights (hg : Defect.Ordered G m) (hy : Defect.Positive y m) (B : Nat) :
    Weights m (layout G) (Defect.weights G B y) :=
  fun _ hi _ _ _ => Defect.weights_range hg hy B hi

theorem evaluate_taylor (hg : Defect.Ordered G m) (B : Nat) (q : Seq) (hi : i < m) :
    evaluate B m (layout G) q i = Defect.taylor G m B q i := by
  rw [evaluate_ratio (layout_topo hg) B q hi, layout, rows_roundtrip]
  rfl

theorem dense_pointwise (hg : Defect.Ordered G m) (B : Nat) :
    Defect.Pointwise G m B (evaluate B m (layout G)) := by
  intro q hq
  obtain ⟨s, hs⟩ := Defect.taylor_pointwise hg B q hq
  refine ⟨s, fun j hj => ?_⟩
  rw [evaluate_taylor hg B q hj]
  exact hs j hj

theorem integer_taylor (hg : Defect.Ordered G m) (hq : Quantized B m (layout G) q) (hi : i < m) :
    integerPoly G m B q i = Defect.taylor G m B q i :=
  (integer_eval (layout_topo hg) hq hi).trans (evaluate_taylor hg B q hi)

private theorem evaluate_congr {g : Nat → Row} (ht : Topo m g) (B : Nat)
    (h : ∀ i, i < m → q i = q' i) (hi : i < m) :
    evaluate B m g q i = evaluate B m g q' i := by
  have hc : Rows B m g q (parallel B m g q') := by
    intro j hj
    rw [h j hj]
    exact parallel_rows ht B q' j hj
  exact evaluate_eq ht hc hi

private theorem weights_congr (hg : Defect.Ordered G m) (B : Nat)
    (h : ∀ i, i < m → y i = z i) (hi : i < m) :
    Defect.weights G B y i = Defect.weights G B z i := by
  have ht := hg i hi
  unfold Defect.weights
  cases e : G i with
  | src _ | recip _ => rfl
  | avg a b p =>
    rw [e, Defect.Gate.Valid] at ht
    rw [Defect.Gate.weight, Defect.Gate.weight, h a (Nat.lt_trans ht.1 hi),
      h b (Nat.lt_trans ht.2.1 hi)]

/-- The integer evaluator is used only on the rounded weights of the actual run.
No assumption about unquantized calls to integerPoly is needed. -/
theorem integer_run (hg : Defect.Ordered G m) (B j : Nat) (hi : i < m) :
    Defect.run G B (integerPoly G m B) j i = Defect.run G B (Defect.taylor G m B) j i := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    let x := Defect.run G B (integerPoly G m B) j
    let y := Defect.run G B (Defect.taylor G m B) j
    have hw : ∀ k, k < m → Defect.weights G B x k = Defect.weights G B y k :=
      fun _ hk => weights_congr hg B (fun _ hl => ih hl) hk
    have he : integerPoly G m B (Defect.weights G B x) i =
        Defect.taylor G m B (Defect.weights G B y) i := by
      exact (integer_eval (layout_topo hg) (stage_quantized G m B x) hi).trans
        ((evaluate_congr (layout_topo hg) B hw hi).trans (evaluate_taylor hg B _ hi))
    change Defect.truncSig B (x i * integerPoly G m B (Defect.weights G B x) i) =
      Defect.truncSig B (y i * Defect.taylor G m B (Defect.weights G B y) i)
    rw [he, show x i = y i from ih hi]

#print axioms dense_pointwise
#print axioms stage_quantized
#print axioms integer_taylor
#print axioms integer_run

end CCV.Series
