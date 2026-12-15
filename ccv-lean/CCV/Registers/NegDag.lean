import CCV.Registers.Slots

namespace CCV.Registers.Neg

open CCV.Sharing CCV.Words CCV.Replay CCV.Series

/-- Each successive layer applies `h` NOTs to the preceding row. In the
    physical layout each NOT has two separately allocated NAND inputs. -/
def nest : Nat → Nat → Expr
  | 0, i => .var i
  | h+1, i => .not (nest h i)

def grid (n h : Nat) : Layers := ⟨n, n, h, fun t u => nest h (t*n+u)⟩
def layout (n : Nat) := grid n (rounds n)
def family (n : Nat) := (layout n).dag n

variable {n t h u : Nat}

theorem valid (n h k : Nat) : (grid n h).Valid k := by
  intro t _ u hu
  change u < n at hu
  change Refs (n+t*n) (nest h (t*n+u)) ∧ (nest h (t*n+u)).depth ≤ h
  induction h with
  | zero => exact ⟨show t*n+u < n+t*n by omega, Nat.le_refl _⟩
  | succ h ih => exact ⟨ih.1, Nat.succ_le_succ ih.2⟩

theorem wire (h t : Nat) (hu : u < n) :
    (grid n h).wire n id (t*n+u) = if t = 0 then u else
      (grid n h).base t u - (grid n h).stride + (slots h - 1) := by
  cases t with
  | zero => simp [Layers.wire, grid, hu]
  | succ t =>
    have e : (t+1)*n + u - n = t*n+u := by rw [Nat.succ_mul]; omega
    have ge : ¬(t+1)*n + u < n := by rw [Nat.succ_mul]; omega
    simp only [Layers.wire, grid, ite_eq_right ge, e, root, Layers.base, Layers.stride,
      Nat.succ_ne_zero, ite_false]
    rw [Nat.succ_mul, Nat.add_mul, Nat.mul_assoc]
    omega

theorem size (n : Nat) : (family n).size = n + n * (n * slots (rounds n)) := rfl

theorem gates (n : Nat) : (family n).size ≤ (n+2)^6 := by
  have cap : 2^rounds n ≤ 2*n+1 := by
    cases n with
    | zero => decide
    | succ n => exact Nat.le_succ_of_le (Nat.le_of_lt (rounds_upper (Nat.succ_pos _)))
  have slots_le : slots (rounds n) ≤ (n+2)^3 := by
    unfold slots
    rw [Nat.pow_succ 2]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add]
    omega
  have a : n * slots (rounds n) ≤ (n+2)^4 := by
    rw [Nat.pow_succ, Nat.mul_comm _ (n+2)]
    exact Nat.mul_le_mul (by omega) slots_le
  have b : n * (n * slots (rounds n)) ≤ (n+2)^5 := by
    rw [Nat.pow_succ, Nat.mul_comm _ (n+2)]
    exact Nat.mul_le_mul (by omega) a
  have c : n ≤ (n+2)^5 := Nat.le_trans (Nat.le_add_right _ 2)
    (Nat.le_self_pow (by decide) _)
  rw [size, Nat.pow_succ, Nat.mul_add]
  omega

def applyNot : Nat → Bool → Bool
  | 0, b => b
  | h+1, b => !applyNot h b

def result (h : Nat) : Nat → Bool → Bool
  | 0, b => b
  | k+1, b => applyNot h (result h k b)

private theorem eval_nest (h i : Nat) (ρ : Env) : (nest h i).eval ρ = applyNot h (ρ i) := by
  induction h <;> simp [nest, Expr.eval, applyNot, *]

theorem run_row (n h k u : Nat) (ρ : Env) :
    (grid n h).run ρ k (k*n+u) = result h k (ρ u) := by
  induction k with
  | zero => simp [Layers.run, result]
  | succ k ih =>
    have e : (k+1)*n+u = (grid n h).count k + u := by
      change (k+1)*n+u = n+k*n+u
      rw [Nat.succ_mul]; omega
    rw [e]
    simp only [Layers.run, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]
    change (nest h (k*n+u)).eval ((grid n h).run ρ k) = _
    rw [eval_nest, ih, result]

theorem correct (x : List Bool) (hu : u < n) :
    let j := (layout n).wire n id (n*n+u)
    j < (family n).size ∧ (family n).eval x j = result (rounds n) n (x[u]?.getD false) ∧
      (family n).depth j ≤ n * (rounds n + 1) := by
  have c := (layout n).correct (j := n*n+u) (valid n (rounds n) n) x
    (show n*n+u < n+n*n by omega)
  unfold layout at c
  simp only [run_row] at c
  exact c

#print axioms valid
#print axioms wire
#print axioms gates
#print axioms correct

end CCV.Registers.Neg
