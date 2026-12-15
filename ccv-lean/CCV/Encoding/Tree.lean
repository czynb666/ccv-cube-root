import CCV.Encoding.TreeFold
import CCV.Words.Wiring

namespace CCV.Encoding

open CCV.Words

variable {w i h d s : Nat} {x : Word}

/-- For subcircuits specified only by depth, charge even repeated occurrences. -/
theorem nodes_lt_pow_of_depth {e : Expr} (he : e.depth ≤ d) : nodes e < 2 ^ (d + 1) := by
  induction d generalizing e with
  | zero =>
    cases e with
    | lit _ | var _ => exact Nat.lt_succ_self 1
    | not _ | and _ _ | or _ _ | xor _ _ =>
      rw [Expr.depth] at he
      exact False.elim (Nat.not_succ_le_zero _ he)
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    have hp : 1 ≤ 2 ^ (d + 1) := Nat.two_pow_pos _
    cases e with
    | lit _ | var _ => exact Nat.add_le_add hp hp
    | not a =>
      rw [Expr.depth] at he
      exact Nat.add_le_add (ih (Nat.le_of_succ_le_succ he)) hp
    | and a b | or a b | xor a b =>
      rw [Expr.depth] at he
      have ⟨ha, hb⟩ := Nat.max_le.mp (Nat.le_of_succ_le_succ he)
      change nodes a + nodes b + 1 + 1 ≤ _
      rw [Nat.add_right_comm (nodes a) (nodes b) 1, Nat.add_assoc (nodes a + 1)]
      exact Nat.add_le_add (ih ha) (ih hb)

private theorem bit_of_val (ρ : Nat → Bool) (x : Word) (hi : i < w) :
    (val ρ w x).testBit i = (x i).eval ρ := by
  have e := congrArg (fun n : Nat => n.testBit i) (Wire.narrow ρ x (show i + 1 ≤ w from hi))
  simp only [Nat.testBit_mod_two_pow, Nat.lt_succ_self, decide_true, Bool.true_and] at e
  rw [← e, Nat.testBit_eq_decide_div_mod_eq, val, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i),
    Nat.div_eq_of_lt (val_lt ρ i x), Nat.zero_add]
  cases (x i).eval ρ <;> rfl

private def checkBit (a : Expr) (b : Bool) : Expr := if b then a else .not a

private theorem eval_checkBit (ρ : Nat → Bool) (a : Expr) (b : Bool) :
    (checkBit a b).eval ρ = true ↔ a.eval ρ = b := by
  cases b <;> simp [checkBit, Expr.eval]

/-- Equality as natural numbers, not equality modulo the width. -/
def eqWordConst (w k : Nat) (x : Word) : Expr :=
  if k < 2 ^ w then allTree w (fun i => checkBit (x i) (k.testBit i)) else .lit false

theorem eval_eqWordConst (ρ : Nat → Bool) (w k : Nat) (x : Word) :
    (eqWordConst w k x).eval ρ = true ↔ val ρ w x = k := by
  unfold eqWordConst
  split
  next hk =>
    rw [eval_allTree]
    simp only [eval_checkBit]
    constructor
    · intro he
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < w
      · rw [bit_of_val ρ x hi, he i hi]
      · have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_not_gt hi)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (val_lt ρ w x) hp),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk hp)]
    · intro he i hi
      rw [← he, bit_of_val ρ x hi]
  next hk =>
    have hlt := Nat.lt_of_lt_of_le (val_lt ρ w x) (Nat.le_of_not_gt hk)
    simp [Expr.eval, Nat.ne_of_lt hlt]

theorem nodes_eqWordConst (k : Nat) (hx : ∀ i, i < w → nodes (x i) ≤ s) :
    nodes (eqWordConst w k x) ≤ w * (s + 2) + 1 := by
  unfold eqWordConst
  split
  · apply nodes_allTree (s := s + 1)
    intro i hi
    unfold checkBit
    split
    · exact Nat.le.step (hx i hi)
    · exact Nat.succ_le_succ (hx i hi)
  · simp [nodes]

theorem depth_eqWordConst_of_le (k : Nat) (hw : w ≤ 2 ^ h) (hx : Shallow w x d) :
    (eqWordConst w k x).depth ≤ d + h + 1 := by
  unfold eqWordConst
  split
  · rw [Nat.add_right_comm]
    apply depth_allTree_of_le hw
    intro i hi
    unfold checkBit
    split
    · exact Nat.le.step (hx i hi)
    · exact Nat.succ_le_succ (hx i hi)
  · simp [Expr.depth]

theorem depth_eqWordConst (k : Nat) (hx : Shallow w x d) :
    (eqWordConst w k x).depth ≤ d + (w.log2 + 2) := by
  simpa only [Nat.add_assoc] using
    depth_eqWordConst_of_le (h := w.log2 + 1) k (Nat.le_of_lt Nat.lt_log2_self) hx

/-- The low bit is at `base`; `k` is fixed before evaluating the input. -/
def eqBits (base w k : Nat) : Expr := eqWordConst w k (fun i => .var (base + i))

theorem eval_eqBits (ρ : Nat → Bool) (base w k : Nat) :
    (eqBits base w k).eval ρ = true ↔ val ρ w (fun i => .var (base + i)) = k :=
  eval_eqWordConst ρ w k _

private theorem nodes_checkVar (j : Nat) (b : Bool) :
    nodes (checkBit (.var j) b) = if b then 1 else 2 := by cases b <;> rfl

theorem nodes_eqBits_eq (base w k : Nat) :
    nodes (eqBits base w k) = if k < 2 ^ w then
      ((List.range w).map fun i => if k.testBit i then 1 else 2).sum +
        (if w = 0 then 1 else w - 1) else 1 := by
  unfold eqBits eqWordConst
  split <;> simp only [nodes_allTree_eq, nodes_checkVar, nodes]

theorem nodes_eqBits (base w k : Nat) : nodes (eqBits base w k) ≤ 3 * w + 1 := by
  rw [Nat.mul_comm]
  exact nodes_eqWordConst (s := 1) k (fun _ _ => Nat.le_refl 1)

theorem depth_eqBits_of_le (base w k : Nat) (hw : w ≤ 2 ^ h) :
    (eqBits base w k).depth ≤ h + 1 := by
  simpa only [eqBits, Nat.zero_add] using
    depth_eqWordConst_of_le (x := fun i => .var (base + i)) (d := 0) k hw
      (fun _ _ => Nat.le_refl 0)

theorem depth_eqBits (base w k : Nat) : (eqBits base w k).depth ≤ w.log2 + 2 :=
  depth_eqBits_of_le base w k (h := w.log2 + 1) (Nat.le_of_lt Nat.lt_log2_self)

#print axioms nodes_lt_pow_of_depth
#print axioms eval_eqWordConst
#print axioms nodes_eqWordConst
#print axioms depth_eqWordConst_of_le
#print axioms depth_eqWordConst
#print axioms eval_eqBits
#print axioms nodes_eqBits_eq
#print axioms nodes_eqBits
#print axioms depth_eqBits_of_le
#print axioms depth_eqBits

end CCV.Encoding
