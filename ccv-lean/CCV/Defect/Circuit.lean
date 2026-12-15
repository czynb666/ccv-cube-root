import CCV.Defect.Multiplier
import CCV.Defect.WeightUpdate

namespace CCV.Defect

abbrev Values := Nat → Rat

inductive Gate where
  | src (b : Bool)
  | recip (a : Nat)
  | avg (a b : Nat) (p : Rat)

abbrev Net := Nat → Gate

def Gate.Valid (v : Nat) : Gate → Prop
  | .src _ => True
  | .recip a => a < v
  | .avg a b p => a < v ∧ b < v ∧ 0 ≤ p ∧ p ≤ 1

def Ordered (G : Net) (m : Nat) : Prop := ∀ v, v < m → (G v).Valid v
def Positive (y : Values) (m : Nat) : Prop := ∀ v, v < m → 0 < y v
def ones : Values := fun _ => 1

def factor : Bool → Rat
  | true => 9/8
  | false => 8/9

def Gate.value (j : Nat) (y : Values) : Gate → Rat
  | .src b => factor b ^ j
  | .recip a => 1 / y a
  | .avg a b p => mix p (y a) (y b)

/-- Only used to specify the proof values of a round; the weights here are rounded. -/
def Gate.ratio (q : Rat) (s : Values) : Gate → Rat
  | .src b => factor b
  | .recip a => 1 / s a
  | .avg a b _ => mix q (s a) (s b)

def localRatio (G : Net) (j : Nat) (y : Values) (v : Nat) : Rat :=
  y v / (G v).value j y

/-- A separate exact evaluation, appending one row at a time. -/
def exactAt (G : Net) (j : Nat) : Nat → Values
  | 0 => ones
  | n+1 => fun v => if v = n then (G n).value j (exactAt G j n) else exactAt G j n v

variable {G : Net} {m v j : Nat} {g : Gate} {x y : Values}

theorem factor_pos (b : Bool) : 0 < factor b := by cases b <;> decide +kernel

theorem factor_false (j : Nat) : factor false ^ j = 1 / (factor true ^ j) := by
  induction j with
  | zero => rw [Rat.pow_zero, Rat.pow_zero]; decide +kernel
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ, ih, show factor false = (factor true)⁻¹ by decide +kernel]
    simp only [Rat.div_def, Rat.one_mul, Rat.inv_mul_rev, Rat.mul_comm]

theorem source_step (b : Bool) (j : Nat) : factor b ^ (j+1) / factor b ^ j = factor b := by
  rw [Rat.pow_succ, Rat.mul_comm, Rat.div_def, Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.pow_pos (factor_pos b))), Rat.mul_one]

theorem Gate.Valid.value_eq (hg : g.Valid v) (h : ∀ a, a < v → x a = y a) :
    g.value j x = g.value j y := by
  cases g with
  | src b => rfl
  | recip a => rw [Gate.value, Gate.value, h a hg]
  | avg a b p => rw [Gate.value, Gate.value, h a hg.1, h b hg.2.1]

theorem Gate.Valid.value_pos (hg : g.Valid v) (hy : Positive y v) (j : Nat) :
    0 < g.value j y := by
  cases g with
  | src b => exact Rat.pow_pos (factor_pos b)
  | recip a =>
    rw [Gate.value, Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (hy a hg)
  | avg a b p => exact mix_pos hg.2.2.1 hg.2.2.2 (hy a hg.1) (hy b hg.2.1)

theorem Positive.restrict (h : Positive y m) (hv : v ≤ m) : Positive y v :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hv)

theorem local_pos (hg : Ordered G m) (hy : Positive y m) (j : Nat) (hv : v < m) :
    0 < localRatio G j y v :=
  Rat.mul_pos (hy v hv) (Rat.inv_pos.mpr ((hg v hv).value_pos (hy.restrict (Nat.le_of_lt hv)) j))

theorem local_start (G : Net) (v : Nat) : localRatio G 0 ones v = 1 := by
  unfold localRatio
  have h : (G v).value 0 ones = 1 := by
    cases G v with
    | src b => exact Rat.pow_zero _
    | recip a => change (1 : Rat) / 1 = 1; decide +kernel
    | avg a b p => unfold Gate.value mix ones; grind
  rw [h]; change (1 : Rat) / 1 = 1; decide +kernel

theorem exact_step (hg : Ordered G m) (j : Nat) (hv : v < m) :
    exactAt G j m v = (G v).value j (exactAt G j m) := by
  induction m generalizing v with
  | zero => omega
  | succ n ih =>
    have he : (G v).value j (exactAt G j (n+1)) = (G v).value j (exactAt G j n) := by
      apply (hg v hv).value_eq
      intro a ha
      simp only [exactAt, ite_eq_right (show a ≠ n by omega)]
    rw [he]
    simp only [exactAt]
    split
    · subst v; rfl
    · exact ih (fun i hi => hg i (Nat.lt_succ_of_lt hi)) (by omega)

theorem exact_pos (hg : Ordered G m) (j : Nat) : Positive (exactAt G j m) m := by
  intro v hv
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rw [exact_step hg j hv]
    exact (hg v hv).value_pos (fun a ha => ih a ha (Nat.lt_trans ha hv)) j

/-- A polynomial evaluator receives just the table of weights. Only the first `m`
rows are required; the proof witness `s` is not an argument of the evaluator. -/
def Pointwise (G : Net) (m B : Nat) (poly : Values → Values) : Prop :=
  ∀ q : Values, (∀ v, v < m → 0 ≤ q v ∧ q v ≤ 1) → ∃ s : Values,
    ∀ v, v < m → s v = (G v).ratio (q v) s ∧ Tail B (poly q v) (s v)

#print axioms exact_step
#print axioms exact_pos
#print axioms local_start

end CCV.Defect
