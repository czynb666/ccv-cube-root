import CCV.MixedKernel.Layered

namespace CCV.MixedKernel.Checks
open CCV.Sharing CCV.MixedCoefficients CCV.MixedSeries CCV.MixedClear

/-- Three signed five-bit words with grid exponent one. The implied last
    coordinate is -1 and det(3,(1,0,-1)) = 6. -/
private def cell : Fin 3 → BitVec 5 :=
  fun i => if i.val = 0 then 6 else if i.val = 1 then 2 else 0

private def p := load 1 (cellWords cell)

private theorem stored : Stored 1 3 (cellWords cell) (3,fun i => if i.val = 0 then 1 else 0) := by
  constructor <;> decide +kernel

private def ratio (q : Fraction) (x : Int) (y : Nat) : Prop :=
  y < q.den ∧ q.num * y = x * q.den

private def sample (read : Port → Fraction) (o : Table 2) : Prop :=
  ratio (read (o.linear 0 0)) (-1) 3 ∧ ratio (read (o.linear 0 1)) 1 6 ∧
  ratio (read (o.quad 1 2 0)) (-3) 4 ∧ ratio (read (o.quad 0 1 1)) (-1) 2

theorem determinant : ratio (mdet p) 6 1 ∧ 0 < p.a.num ∧ 0 < (mdet p).num := by
  unfold ratio
  decide +kernel

private theorem sample_of_table {D : Replay.Dag} {xs : List Bool} {ρ : Env} {d B : Nat}
    {o : Table 2} (h : TableAt (dagTrace D xs) ρ D.size d B o p) : sample (observe D xs B) o := by
  have a := h.A 0 (by decide)
  have q := h.Q 1 (by decide) 2 (by decide)
  have r := h.Q 0 (by decide) 1 (by decide)
  unfold sample Table.linear Table.quad
  rw [(read_entry (a.coord h.zero 0)).2.2, (read_entry (a.coord h.zero 1)).2.2,
    (read_entry (q.coord h.zero 0)).2.2, (read_entry (r.coord h.zero 1)).2.2]
  unfold ratio
  decide +kernel

private def testB (B : Nat) := rowB B 5 2 1 (MixedBridge.wordsIn 5 id)

/-- The sample concerns the observed DAG buses, not just the closed formulas.
    It works at every sufficiently large allocation width. -/
theorem signed_outputs (B : Nat) (hb : entryBits 2 1 3 0 ≤ B) :
    let D := fromInputs 15 (testB B)
    let r := observe D (cellTape cell) B
    let o := (testB B 15).out
    ratio (r (o.linear 0 0)) (-1) 3 ∧ ratio (r (o.linear 0 1)) 1 6 ∧
      ratio (r (o.quad 1 2 0)) (-3) 4 ∧ ratio (r (o.quad 0 1 1)) (-1) 2 := by
  have hc := (fits_entries hb).parent
  have hw : 5 ≤ B+2 := by unfold loadBits at hc; omega
  have hu := cell_rep (z := cell) (inputs_rep 15 (testB B) (cellTape cell))
  have hs := row_spec (by decide) hb (by decide) hw stored hu determinant.2
  obtain ⟨he,_,_,ht⟩ := compile_spec (d := inputsDag 15) (p := testB B) (x := cellTape cell) hs
  have he' : (fromInputs 15 (testB B)).size = 3*5 + rowN B 2 := he
  rw [← he'] at ht
  exact sample_of_table ht

#print axioms determinant
#print axioms signed_outputs

end CCV.MixedKernel.Checks
