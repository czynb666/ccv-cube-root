import CCV.StageCursor.Interface

namespace CCV.StageCursor
open Sharing SeriesDag SeriesDag.Dynamic
open Mantissa (Bank Lines advanceB advanceN startB startN updateN updateRoots factorWidth)

private theorem dbl_size (B m b t : Nat) (p : Pins) (q : Lines) :
    (idblB B m p q t b).size = imatN (Series.width B m) m + t*dblN (Series.width B m) m := by
  induction t with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero, idblB]
    simp only [imatB, imatN, seqB, parB, zlitB, pureB, Nat.mul_one, Nat.add_zero]
  | succ t ih =>
    rw [idblB, Nat.succ_mul, ← Nat.add_assoc]
    simp only [seqB,dblStepB,dblN,parB,pureB,Nat.add_zero,ih]

private theorem fill_size (B m b t : Nat) (p : Pins) (S : Matrix) :
    (SeriesDag.Table.fillB B m p S t b).size = Series.width B m + t*SeriesDag.Table.stepN B m := by
  induction t with
  | zero => simp only [SeriesDag.Table.fillB,seqB,pureB,zlitB,parB,Nat.zero_mul,Nat.mul_one,Nat.add_zero]
  | succ t ih =>
    rw [SeriesDag.Table.fillB,Nat.succ_mul,← Nat.add_assoc]
    simp only [SeriesDag.Table.stepB,SeriesDag.Table.stepN,SeriesDag.Table.rhsB,SeriesDag.Table.rhsN,
      seqB,pureB,zlitB,parB,Nat.mul_one,Nat.add_zero,ih]

theorem eval_size (B m b : Nat) (p : Pins) (q : Lines) : (evalB B m p q b).size = evalN B m := by
  simp only [evalB,evalN,geomB,geomN,tableB,tableN,substB,substN,seqB,pureB,parB,
    dbl_size,fill_size,Nat.add_zero]

theorem step_size (m B j b : Nat) (p : Pins) (s : Bank) :
    (stepB m B j p s b).size = stepN m B j := by
  simp only [stepB,stepN,seqB,eval_size]
  rfl

theorem iterate_size (m B j b : Nat) (p : Pins) :
    (iterateB m B p j b).size = iterateN m B j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterateB]
    simp only [seqB,ih,step_size]
    rfl

def laneRoot (m B j b u : Nat) :=
  let W := factorWidth B m
  let a := b + ratesN m B j + evalN B m + unitN W + u * updateN B W j
  updateRoots a B W j

theorem step_out (m B j b u : Nat) (p : Pins) (s : Bank) :
    (stepB m B j p s b).out u = laneRoot m B j b u := by
  simp only [stepB,seqB,eval_size,advanceB,parB,Mantissa.updateB_roots]
  rfl

/-- To recover any earlier bank, it suffices to count the prefix up to
    the last step. The incoming wires of that step are irrelevant. -/
def bankAt (m B b h : Nat) : Bank := fun u =>
  if h < 1 then (startB B b).out u else laneRoot m B (h-1) (b + iterateN m B (h-1)) u

theorem iterate_out (m B b h : Nat) (p : Pins) : (iterateB m B p h b).out = bankAt m B b h := by
  funext u
  cases h with
  | zero => rw [bankAt,ite_eq_left (by decide),iterateB]
  | succ t =>
    rw [bankAt,ite_eq_right (by omega),Nat.add_sub_cancel,iterateB]
    simp only [seqB,iterate_size,step_out]

variable {m B j b h q : Nat} {p : Pins}

theorem prefix_mono (hj : j ≤ h) : iterateN m B j ≤ iterateN m B h := by
  induction hj with
  | refl => exact Nat.le_refl _
  | @step h _ ih => exact Nat.le_trans ih (Nat.le_add_right (iterateN m B h) (stepN m B h))

theorem prefix_gate (hj : j ≤ h) (hq : q < iterateN m B j) :
    (iterateB m B p h b).gate q = (iterateB m B p j b).gate q := by
  induction hj with
  | refl => rfl
  | @step h he ih =>
    have hq' := Nat.lt_of_lt_of_le hq (prefix_mono he)
    rw [iterateB]
    simp only [seqB,iterate_size,ite_eq_left hq',ih]

theorem step_gate (hj : j < h) (lo : iterateN m B j ≤ q) (hi : q < iterateN m B (j+1)) :
    (iterateB m B p h b).gate q =
    (stepB m B j p (bankAt m B b j) (b+iterateN m B j)).gate (q-iterateN m B j) := by
  rw [prefix_gate hj hi,iterateB]
  simp only [seqB,iterate_size,ite_eq_right (Nat.not_lt.mpr lo),iterate_out]

#print axioms eval_size
#print axioms iterate_size
#print axioms iterate_out
#print axioms step_gate

end CCV.StageCursor
