import CCV.Series.IntegerEval
import CCV.Ratio.Main

namespace CCV.Series

def exportRow : Row → Ratio.Row
  | .plus => .plus
  | .minus => .minus
  | .inv a => .inv a
  | .avg a b => .avg a b

def importRow : Ratio.Row → Row
  | .plus => .plus
  | .minus => .minus
  | .inv a => .inv a
  | .avg a b => .avg a b

def exportRows (g : Nat → Row) := fun i => exportRow (g i)
def importRows (g : Nat → Ratio.Row) := fun i => importRow (g i)

theorem rows_roundtrip (g : Nat → Ratio.Row) : exportRows (importRows g) = g := by
  funext i
  unfold exportRows importRows
  cases g i <;> rfl

theorem rs_ratio (n : Nat) (f : Seq) : rs n f = Ratio.rs n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rs_succ, Ratio.rs_succ, ih]

theorem poly_ratio (B : Nat) (x : Seq) : poly B x = Ratio.poly B x := rs_ratio _ _

theorem equation_ratio (B : Nat) (c : Mat) (i : Nat) (w : Rat) (r : Row) :
    Equation B c i w r ↔ Ratio.Equation B c i w (exportRow r) := by
  cases r with
  | plus | minus | avg _ _ => rfl
  | inv a => simp only [Equation, exportRow, Ratio.Equation, Recip, Ratio.Recip, rs_ratio]

variable {B m i k : Nat} {g : Nat → Row} {q : Seq}

theorem topo_ratio : Topo m g ↔ Ratio.Topo m (exportRows g) := by
  have e (i : Nat) : Row.earlier i (g i) ↔ Ratio.Row.earlier i (exportRows g i) := by
    unfold exportRows
    cases g i <;> rfl
  exact ⟨fun ht j hj => (e j).mp (ht j hj), fun ht j hj => (e j).mpr (ht j hj)⟩

theorem weights_ratio (hw : Weights m g q) : Ratio.Weights m (exportRows g) q := by
  intro i hi a b h
  apply hw i hi a b
  unfold exportRows at h
  cases e : g i <;> simp only [e, exportRow, Ratio.Row.avg.injEq] at h
  all_goals first | contradiction | rw [h.1, h.2]

/-- The independent row-major recurrence supplies one instance of the finite specification. -/
theorem ratio_rows (ht : Topo m g) (B : Nat) (q : Seq) :
    Rows B m g q (Ratio.coeffs B m (exportRows g) q) := fun _ hi =>
  (equation_ratio _ _ _ _ _).mpr (Ratio.coeffs_spec (topo_ratio.mp ht) hi)

theorem parallel_ratio (ht : Topo m g) (B : Nat) (q : Seq) (hi : i < m) :
    Agree B (parallel B m g q i) (Ratio.coeffs B m (exportRows g) q i) :=
  parallel_agree ht (ratio_rows ht B q) hi

theorem evaluate_ratio (ht : Topo m g) (B : Nat) (q : Seq) (hi : i < m) :
    evaluate B m g q i = Ratio.poly B (Ratio.coeffs B m (exportRows g) q i) :=
  (evaluate_eq ht (ratio_rows ht B q) hi).trans (poly_ratio _ _)

/-- The bound used by the width proofs is a theorem, not a condition on the input table. -/
theorem parallel_bound (ht : Topo m g) (hw : Weights m g q) (B : Nat) :
    CoeffBound B m (parallel B m g q) := by
  intro i hi k hk
  rw [parallel_ratio ht B q hi k hk]
  exact (Ratio.uniform_rows (B := B) (topo_ratio.mp ht) (weights_ratio hw) hi).bound k hk

theorem integer_ratio (ht : Topo m g) (hq : Quantized B m g q) (hi : i < m) :
    (∀ k, k ≤ B → decode (k*B*m) (itable B m g (weightCodes B q) B i k) =
      Ratio.coeffs B m (exportRows g) q i k) ∧
    decode (outputScale B m) (ievaluate B m g (weightCodes B q) i) =
      Ratio.poly B (Ratio.coeffs B m (exportRows g) q i) :=
  ⟨fun k hk => (integer_coeff ht hq hi hk).trans (parallel_ratio ht B q hi k hk),
    (integer_eval ht hq hi).trans (evaluate_ratio ht B q hi)⟩

#print axioms parallel_ratio
#print axioms parallel_bound
#print axioms integer_ratio

end CCV.Series
