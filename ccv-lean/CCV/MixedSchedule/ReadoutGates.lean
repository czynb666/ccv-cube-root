import CCV.MixedSchedule.ReadoutWords

namespace CCV.MixedSchedule.Readout

open Words

variable {P n a : Nat}

abbrev Address (n : Nat) := Fin n → Nat → Nat

/-- A flat bank uses `row = 0` for the first cell. -/
def rowAddress (P n row : Nat) : Address n := fun i j => (row*n+i.val)*width P n + j

def Inputs (addr : Address n) (ρ : Nat → Bool) (v : Cell P n) : Prop :=
  ∀ i, sval ρ (width P n) (fun j => .var (addr i j)) = (v i).toInt

def Tests.eval (t : Tests n Expr) (ρ : Nat → Bool) : Tests n Bool :=
  ⟨t.bit.eval ρ, fun i => (t.p i).eval ρ, fun i => (t.q i).eval ρ⟩

def Tests.bounded (t : Tests n Expr) (d : Nat) : Prop :=
  t.bit.depth ≤ d ∧ (∀ i, (t.p i).depth ≤ d) ∧ (∀ i, (t.q i).depth ≤ d)

section Circuit

open Bus

variable (P : Nat) (addr : Address (a+1))

private def freeW (i : Fin (a+1)) : Bus P (a+1) 0 :=
  if h : i.val < a then input P (a+1) (addr (Fin.succ ⟨i.val,h⟩)) else num P (a+1) 0

private def vectorW : Fin (a+1) → Bus P (a+1) 2 :=
  let mass := sum (freeW P addr)
  fun i => ((freeW P addr i).extend 1).minus
    (if i = Fin.last a then mass else (num P (a+1) 0).extend 1)

private def squareW : Bus P (a+1) 5 :=
  let z := vectorW P addr
  ((num P (a+1) (a+1)).extend 4).times (sum (fun i => (z i).times (z i)))

private def shiftedW : Bus P (a+1) 1 :=
  (gridWord P (a+1)).plus (input P (a+1) (addr 0))

private def weightedW : Bus P (a+1) 2 :=
  ((num P (a+1) a).extend 1).times (shiftedW P addr)

private def detW : Bus P (a+1) 6 :=
  let prod := (weightedW P addr).times ((shiftedW P addr).extend 2)
  (prod.extend 5).minus (squareW P addr)

private def compareW {i : Nat} (x y : Bus P n i) (_h : i ≤ 7 := by decide) : Expr := x.le y

/-- Fan-in two gates with fixed input indices. Levels 1..7 hold integer
    intermediates; the last layer compares and the bit port conjoins. -/
def gates : Tests (a+1) Expr :=
  let c := num P (a+1) a
  let three := num P (a+1) 3
  let g := gridWord P (a+1)
  let x3 := three.times (input P (a+1) (addr 0))
  let b := (g.extend 1).minus x3
  let left := ((num P (a+1) 9).extend 5).times (squareW P addr)
  let right := ((c.extend 2).times b).times (b.extend 3)
  let u := (weightedW P addr).extend 3
  let t := (three.extend 6).times (detW P addr)
  let g4 := ((num P (a+1) 4).times g).extend 4
  let z := vectorW P addr
  let nz := fun i => ((num P (a+1) (a+1)).extend 2).times (z i)
  ⟨.and (compareW P x3 (g.extend 1)) (compareW P left (right.extend 6)),
   fun i => compareW P t ((g4.times (u.minus (nz i))).extend 7),
   fun i => compareW P t ((g4.times (u.plus (nz i))).extend 7)⟩

end Circuit

variable {addr : Address (a+1)} {ρ : Nat → Bool} {v : Cell P (a+1)}

private theorem free_val (hv : Inputs addr ρ v) (i : Fin (a+1)) :
    (freeW P addr i).value ρ = free v i := by
  rw [freeW, free]
  split
  · rw [Bus.input_val, hv _]
  · rw [Bus.num_val]; rfl

private theorem vector_val (hv : Inputs addr ρ v) (i : Fin (a+1)) :
    (vectorW P addr i).value ρ = vector v i := by
  simp only [vectorW, Bus.minus_val, Bus.extend_val, free_val hv, vector]
  split
  · simp only [Bus.sum_val, free_val hv]
  · rw [Bus.extend_val, Bus.num_val]; rfl

private theorem square_val (hv : Inputs addr ρ v) :
    (squareW P addr).value ρ = weightedSquare v := by
  simp only [squareW, Bus.times_val, Bus.extend_val, Bus.num_val, Bus.sum_val, vector_val hv,
    weightedSquare]

private theorem weighted_val (hv : Inputs addr ρ v) :
    (weightedW P addr).value ρ = (a : Int)*(Series.radix (bits P (a+1)) + (v 0).toInt) := by
  simp only [weightedW, shiftedW, Bus.times_val, Bus.extend_val, Bus.num_val, Bus.plus_val,
    Bus.grid_val, Bus.input_val, hv 0]

private theorem det_val (hv : Inputs addr ρ v) :
    (detW P addr).value ρ = shiftedDet v := by
  simp only [detW, Bus.minus_val, Bus.extend_val, Bus.times_val, weighted_val hv, shiftedW,
    Bus.plus_val, Bus.input_val, hv 0, Bus.grid_val, square_val hv, shiftedDet]

private theorem compare_val {i : Nat} (x y : Bus P n i) (h : i ≤ 7) :
    (compareW P x y h).eval ρ = decide (x.value ρ ≤ y.value ρ) :=
  Bus.le_val ρ x y (by omega)

theorem gates_eval (hv : Inputs addr ρ v) : (gates P addr).eval ρ = tests v := by
  simp only [gates, Tests.eval, Expr.eval, compare_val, Bus.extend_val, Bus.times_val,
    Bus.plus_val, Bus.minus_val, Bus.grid_val, Bus.input_val, hv 0, Bus.num_val,
    square_val hv, vector_val hv, weighted_val hv, det_val hv, tests]
  rfl

private theorem compare_depth {i : Nat} (x y : Bus P n i) (h : i ≤ 7) :
    (compareW P x y h).depth ≤ latency P n 8 :=
  Nat.le_trans (x.le_depth y) (Nat.mul_le_mul_right _ (by omega : i+1 ≤ 8))

theorem gates_depth (P : Nat) (addr : Address (a+1)) :
    (gates P addr).bounded (latency P (a+1) 8 + 1) := by
  dsimp only [Tests.bounded, gates]
  refine ⟨?_, fun _ => Nat.le.step (compare_depth _ _ (by decide : 7 ≤ 7)),
    fun _ => Nat.le.step (compare_depth _ _ (by decide : 7 ≤ 7))⟩
  rw [Expr.depth]
  exact Nat.succ_le_succ (Nat.max_le.mpr ⟨compare_depth _ _ (by decide : 1 ≤ 7),
    compare_depth _ _ (by decide : 6 ≤ 7)⟩)

/-- This equality holds on every bit pattern, without a sign or positivity promise. -/
theorem select_gates (hv : Inputs addr ρ v) (k : Model.Kind) :
    select ((gates P addr).eval ρ) k = readout k v := by rw [gates_eval hv]; rfl

#print axioms gates_eval
#print axioms gates_depth
#print axioms select_gates

end CCV.MixedSchedule.Readout
