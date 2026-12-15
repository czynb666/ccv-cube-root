import CCV.Sharing.Arith
import CCV.Sharing.Backend

namespace CCV.Generator.Rows

open CCV.Sharing CCV.Replay CCV.Words

/-- Shift distances and unit positions are fixed in the program, not on
    the tape. The zero extension doubles the width. -/
inductive Kind where
  | zero
  | unit (j : Nat)
  | extend
  | push (k : Nat)
  | drop (k : Nat)

def cols (n : Nat) : Kind → Nat
  | .extend => n+n
  | _ => n

def build (n : Nat) : Kind → Build Bus
  | .zero => zeroB n
  | .unit j => unitB n j
  | .extend => lowB (n+n) n id
  | .push k => pushB n k id
  | .drop k => dropB n k id

def pass (j : Nat) : Gate := .bin .and j j

def record (n i : Nat) : Kind → Gate
  | .zero => .lit false
  | .unit j => .lit (decide (i = j))
  | .extend => if i < n then pass i else .lit false
  | .push k => if k ≤ i then pass (i-k) else .lit false
  | .drop k => if k+i < n then pass (k+i) else .lit false

def expr (n : Nat) : Kind → Word
  | .zero => fun _ => .lit false
  | .unit j => Wire.unitAt j
  | .extend => Wire.low n Expr.var
  | .push k => Wire.push k Expr.var
  | .drop k => Wire.drop n k Expr.var

def family (k : Kind) (n : Nat) := fromInputs n (build n k)

variable {n i : Nat} {k : Kind}

theorem spec (k : Kind) (n : Nat) (x : List Bool) :
    Safe n (build n k n) ∧
    Rep (dagTrace (family k n) x) (inputEnv x) (n + cols n k) 1 (cols n k)
      (build n k n).out (expr n k) := by
  have h := inputs_rep n (build n k) x
  have e := extend_exec (inputsDag n) (build n k n) x
  cases k with
  | zero =>
    have a := ((zeroB_spec (ρ := inputEnv x) (d := 0) n).run e).2
    rw [zeroN_eq] at a
    exact a
  | unit j =>
    have a := ((unitB_spec (ρ := inputEnv x) (d := 0) n j).run e).2
    rw [unitN_eq] at a
    exact a
  | extend =>
    have a := ((lowB_spec (n+n) h).run e).2
    rw [lowN_eq] at a
    exact a
  | push j =>
    have a := ((pushB_spec j h).run e).2
    rw [pushN_eq] at a
    exact a
  | drop j =>
    have a := ((dropB_spec j h).run e).2
    rw [dropN_eq] at a
    exact a

theorem size (k : Kind) (n : Nat) : (family k n).size = n + cols n k := by
  change n + (build n k n).size = _
  cases k <;> simp [build, cols, pushN_eq, dropN_eq, lowN_eq, unitN_eq, zeroN_eq]

theorem size_bound (k : Kind) (n : Nat) : (family k n).size ≤ (n+2)^2 := by
  rw [size, Nat.pow_succ, Nat.pow_one, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  cases k <;> simp only [cols] <;> omega

theorem addr (k : Kind) (n i : Nat) : (build n k n).out i = n+i := by
  cases k <;> simp [build, zeroB, unitB, lowB, pushB, dropB, patches, parB, patch, root,
    slots]

theorem output (x : List Bool) (hi : i < cols n k) :
    n+i < (family k n).size ∧ (family k n).depth (n+i) ≤ 1 ∧
    (family k n).eval x (n+i) = (expr n k i).eval (inputEnv x) := by
  have h := (spec k n x).2 i hi
  rw [addr] at h
  exact ⟨by rw [size]; omega, h.depth, h.eval⟩

theorem input (hi : i < n) : (family k n).gate i = .inp i :=
  extend_gate_old (inputsDag n) _ hi

theorem gate (hi : i < cols n k) : (family k n).gate (n+i) = record n i k := by
  have hs : (build n k n).size = cols n k := Nat.add_left_cancel (size k n)
  have h := (extend_exact_iff (inputsDag n) (build n k n)).mpr (spec k n []).1 i
    (by rwa [hs])
  refine h.trans ?_
  cases k <;> simp [build, zeroB, unitB, lowB, pushB, dropB, patches, parB, patch,
    slots, Wire.low, Wire.unitAt, Wire.drop, Wire.push, record, pass, slot, padGate,
    show i % 1 = 0 by omega] <;>
    split <;> rfl

#print axioms gate
#print axioms output
#print axioms size_bound

end CCV.Generator.Rows
