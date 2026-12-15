import CCV.Series.DefectBridge
import CCV.Defect.Chop
import CCV.Defect.Evaluator

namespace CCV.Series

variable {G : Defect.Net} {m h i j B : Nat}

def productScale (B m j : Nat) : Nat := B-1+(j+1)+outputScale B m

/-- With the current values on their common grid the only extra alignment is a factor two. -/
def productCode (G : Defect.Net) (B m j : Nat) (y : Seq) (i : Nat) : Int :=
  let w := weightCodes B (Defect.weights G B y)
  encode (B-1+j) (y i) * ievaluate B m (layout G) w i * 2

theorem taylor_grid (hg : Defect.Ordered G m) (y : Seq) (B : Nat) (hi : i < m) :
    Grid (outputScale B m) (Defect.taylor G m B (Defect.weights G B y) i) := by
  rw [← evaluate_taylor hg B _ hi]
  exact evaluate_grid (layout_topo hg) (stage_quantized G m B y) hi

theorem product_code_eq (hg : Defect.Ordered G m) {y : Seq} (hy : Defect.Stored B j (y i))
    (hi : i < m) :
    (productCode G B m j y i : Rat) =
      Defect.productAt G B (Defect.taylor G m B) y i * (2:Rat)^productScale B m j := by
  obtain ⟨a, _, _, ha⟩ := hy.align
  have ha' : encode (B-1+j) (y i) = (a:Int) := by
    apply encode_of_cast
    rw [Rat.intCast_natCast, ha]
  let q := Defect.weights G B y
  have e : ievaluate B m (layout G) (weightCodes B q) i =
      encode (outputScale B m) (Defect.taylor G m B q i) := by
    rw [← evaluate_taylor hg B q hi]
    exact isubst_prefix_exact (layout_topo hg) (stage_quantized G m B y) hi (Nat.le_refl _)
  change ((encode (B-1+j) (y i) * ievaluate B m (layout G) (weightCodes B q) i * 2 : Int) : Rat) =
    y i * Defect.taylor G m B q i * (2:Rat)^productScale B m j
  rw [e, ha', Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast, ← ha,
    (taylor_grid hg y B hi).cast_encode, productScale, two_add _ (outputScale B m), ← Nat.add_assoc,
    Rat.pow_succ]
  change y i * (2:Rat)^(B-1+j) * (Defect.taylor G m B q i * 2^outputScale B m) * 2 = _
  grind

/-- The product threshold tests use the concrete integer from the series evaluator. -/
theorem chop_input (hg : Defect.Ordered G m) (h j : Nat) (hi : i < m) :
    let B := Defect.bits m h
    let y := Defect.stage G m h j
    let x := Defect.productAt G B (Defect.taylor G m B) y i
    let F := productScale B m j
    Defect.ChopTests B (j+1) F x ∧
      0 < productCode G B m j y i ∧ productCode G B m j y i < radix (F+(j+1)+1) ∧
      x * (2:Rat)^F = (productCode G B m j y i : Rat) := by
  let B := Defect.bits m h
  let y := Defect.stage G m h j
  have hc := Defect.product_chop (j := j) (L := outputScale B m) hg
    (Defect.taylor_pointwise hg B) (Defect.bits_pos m h) (Defect.tau_bits_le m h) hi
    (taylor_grid hg y B hi)
  have eq := product_code_eq hg (Defect.stage_stored hg h j hi) hi
  refine ⟨hc, ?_, ?_, eq.symm⟩
  · obtain ⟨n, hn, _, he, _⟩ := hc
    apply Rat.intCast_pos.mp
    rw [eq.trans he]
    exact Rat.natCast_pos.mpr hn
  · obtain ⟨n, _, hn, he, _⟩ := hc
    apply Rat.intCast_lt_intCast.mp
    rw [eq.trans he, radix, Rat.intCast_natCast]
    exact Rat.natCast_lt_natCast.mpr hn

#print axioms taylor_grid
#print axioms product_code_eq
#print axioms chop_input

end CCV.Series
