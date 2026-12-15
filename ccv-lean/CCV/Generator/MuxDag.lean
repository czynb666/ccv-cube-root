import CCV.Sharing.Arith
import CCV.Sharing.Backend

namespace CCV.Generator.Mux

open CCV.Replay CCV.Sharing CCV.Words

/-- Two independent `n`-bit words, separated by their common selector. -/
def inputs (n : Nat) := n + 1 + n
def right (n j : Nat) := n + 1 + j
def build (n : Nat) := chooseB n n id (right n)
def family (n : Nat) := fromInputs (inputs n) (build n)

inductive Slot where
  | pad | ctrl | lhs | rhs
  | pair (op : Op) (gap : Nat)

/-- The fixed postorder template, not a table of addresses. -/
def recipe : Nat → Slot
  | 2 | 7 | 8 => .ctrl
  | 5 => .lhs
  | 6 | 13 => .pair .and 4
  | 9 => .pair .nand 2
  | 12 => .rhs
  | 14 => .pair .or 8
  | _ => .pad

def Slot.gate (n j i : Nat) : Slot → Gate
  | .pad => .lit false
  | .ctrl => .bin .and n n
  | .lhs => .bin .and j j
  | .rhs => .bin .and (right n j) (right n j)
  | .pair op gap => .bin op (i-gap) (i-1)

variable {n j t i : Nat}

theorem size (n : Nat) : (family n).size = inputs n + n * 15 := rfl

theorem spec (n : Nat) (x : List Bool) :
    Safe (inputs n) (build n (inputs n)) ∧
    Rep (dagTrace (family n) x) (inputEnv x) (inputs n + n*15) 4 n
      (build n (inputs n)).out (Wire.choose (.var n) Expr.var (fun j => .var (right n j))) := by
  have h := inputs_rep (inputs n) (build n) x
  have hl : Rep (dagTrace (family n) x) (inputEnv x) (inputs n) 0 n id Expr.var :=
    fun i hi => h i (by unfold inputs; omega)
  have hr : Rep (dagTrace (family n) x) (inputEnv x) (inputs n) 0 n (right n)
      (fun j => .var (right n j)) := fun i hi => h (right n i) (by unfold right inputs; omega)
  have hc := h n (by unfold inputs; omega)
  exact ((chooseB_spec hc hl hr).run (extend_exec (inputsDag (inputs n)) (build n (inputs n)) x)).2

theorem output (x : List Bool) (hj : j < n) :
    let addr := inputs n + j*15 + 14
    addr < (family n).size ∧ (family n).depth addr ≤ 4 ∧
    (family n).eval x addr =
      if x[n]?.getD false then x[j]?.getD false else x[right n j]?.getD false := by
  have bit := (spec n x).2 j hj
  refine ⟨bit.lt, bit.depth, bit.eval.trans ?_⟩
  simp only [Wire.choose, Expr.eval, inputEnv]
  cases x[n]?.getD false <;> simp

private theorem slot_eq (hj : j < n) (ht : t < 15) (b : Nat) :
    slot (arithSrc n id (right n) n) 3
      (Wire.choose (.var (n+n)) Expr.var (rhsPorts n) j) b t =
      Slot.gate n j (b+t) (recipe t) := by
  have hc : arithSrc n id (right n) n (n+n) = n := by
    simp [arithSrc, show ¬n+n < n by omega]
  have hl : arithSrc n id (right n) n j = j := by simp [arithSrc, hj]
  have hr : arithSrc n id (right n) n (n+j) = right n j := by
    simp [arithSrc, show ¬n+j < n by omega, hj]
  simp only [Wire.choose, rhsPorts, slot, hc, hl, hr]
  have cases15 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
      t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 := by omega
  rcases cases15 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst t <;> rfl

theorem gate_input (hi : i < inputs n) : (family n).gate i = .inp i :=
  extend_gate_old (inputsDag (inputs n)) _ hi

theorem gate_patch (hi : i < n * 15) :
    (family n).gate (inputs n + i) = Slot.gate n (i/15) (inputs n + i) (recipe (i%15)) := by
  have h := (extend_exact_iff (inputsDag (inputs n)) (build n (inputs n))).mpr
    (spec n []).1 i hi
  refine h.trans ?_
  have hj : i/15 < n := by omega
  have e : inputs n + i = inputs n + i/15*15 + i%15 := by omega
  rw [e]
  exact slot_eq hj (Nat.mod_lt _ (by decide)) _

theorem size_bound (n : Nat) : (family n).size ≤ (n+2)^3 := by
  have hs : n ≤ n*n := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => rw [Nat.mul_succ]; omega
  simp only [size, inputs, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add]
  have := Nat.mul_assoc 2 n n
  have : n * 2 * n = 2 * (n*n) := by rw [Nat.mul_comm n 2, Nat.mul_assoc]
  omega

#print axioms output
#print axioms gate_patch
#print axioms size_bound

end CCV.Generator.Mux
