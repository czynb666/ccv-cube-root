import CCV.MixedOut.Base

namespace CCV.MixedOut

open MixedSchedule Sharing

variable {P n k z d : Nat} {v : Trace} {ρ : Env} {addr : Readout.Address n} {u : Cell P n}

theorem Term.bus_value (hu : Readout.Inputs addr ρ u) (x : Term n k) :
    (x.bus P addr).value ρ = x.val u := by
  induction x with
  | input i => rw [bus, Readout.Bus.input_val, hu, val]
  | num c hc => rw [bus, Readout.Bus.num_val, val]
  | grid => rw [bus, Readout.Bus.grid_val, val]
  | lift x ih => rw [bus, Readout.Bus.extend_val, ih, val]
  | plus x y h ix iy => rw [bus, Readout.Bus.plus_val, ix, iy, val]
  | minus x y h ix iy => rw [bus, Readout.Bus.minus_val, ix, iy, val]
  | times x y h ix iy => rw [bus, Readout.Bus.times_val, ix, iy, val]
  | sum x h ih => rw [bus, Readout.Bus.sum_val, val]; exact congrArg Readout.total (funext ih)

theorem RowWires.sources (h : RowWires v ρ z d u addr) : Sources v z d P addr := by
  intro i j hj
  have a := h i j hj
  exact ⟨a.lt,rfl,a.depth⟩

theorem RowWires.inputs (h : RowWires v ρ z d u addr) : Readout.Inputs addr v.val u := by
  intro i
  exact word_sval (fun j hj => (h i j hj).eval)

theorem Sources.mono {z' d' : Nat} (h : Sources v z d P addr) (hz : z ≤ z') (hd : d ≤ d') :
    Sources v z' d' P addr := fun i => (h i).mono hz hd

private theorem cmp_room (P n : Nat) : Readout.work P n 7 ≤ 2^Readout.height P n := by
  have h : Readout.work P n 7 ≤ Readout.work P n 8 :=
    Nat.mul_le_mul_right _ (by decide : 2^7 ≤ 2^8)
  exact Nat.le_trans h (Nat.le_trans (Nat.le_add_right _ n) (Series.rounds_cover _))

/-- A pair of disjoint word computations reading the same input bus, then
    a single signed comparison. Neither computation reads the other's gates. -/
theorem compare_spec {emit : Compiler} (hc : CompileLaw emit) : CompareLaw emit := by
  intro P n v ρ z d u addr hu x y
  rw [cmpB, cmpN, cmpD, ← Nat.add_assoc z, ← Nat.add_assoc (z+wordN P n 7), ← Nat.add_assoc d]
  refine Spec.seq (hc hu.sources x) ?_
  intro a ha
  have hl := hu.sources.mono (Nat.le_add_right z (wordN P n 7)) (Nat.le_refl _)
  refine Spec.seq (hc hl y) ?_
  intro b hb
  refine (sleB_spec (Readout.height P n) (ha.mono (Nat.le_add_right _ _) (Nat.le_refl _)) hb).map ?_
  intro j hj
  refine ⟨hj.lt,?_,hj.depth⟩
  rw [hj.eval, Words.eval_sle v.val (cmp_room P n)]
  change decide ((x.bus P addr).value v.val ≤ (y.bus P addr).value v.val) =
    decide (x.val u ≤ y.val u)
  rw [Term.bus_value hu.inputs, Term.bus_value hu.inputs]

#print axioms Term.bus_value
#print axioms compare_spec

end CCV.MixedOut
