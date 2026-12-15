import CCV.Words.Base

namespace CCV.Encoding

open CCV.Words

/-- Number of syntactic occurrences, including constants and input variables. -/
def nodes : Expr → Nat
  | .lit _ | .var _ => 1
  | .not a => nodes a + 1
  | .and a b | .or a b | .xor a b => nodes a + nodes b + 1

private def merge (b : Bool) (x y : Expr) : Expr :=
  if b then .and x y else .or x y

/-- Split the interval into adjacent halves, without padding or duplicating leaves.
    `b` is the empty result: true for conjunction and false for disjunction. -/
private def balanced (b : Bool) (n : Nat) (f : Nat → Expr) : Expr :=
  if n = 0 then .lit b else if n = 1 then f 0 else
    let l := n / 2
    merge b (balanced b l f) (balanced b (n - l) (fun i => f (l + i)))
termination_by n
decreasing_by all_goals omega

def anyTree (n : Nat) (f : Nat → Expr) : Expr := balanced false n f

def allTree (n : Nat) (f : Nat → Expr) : Expr := balanced true n f

variable {n s d h : Nat} {f : Nat → Expr}

private theorem balanced_zero (b : Bool) (f : Nat → Expr) : balanced b 0 f = .lit b := by
  rw [balanced, ite_eq_left rfl]

private theorem balanced_one (b : Bool) (f : Nat → Expr) : balanced b 1 f = f 0 := by
  rw [balanced, ite_eq_right (by decide), ite_eq_left rfl]

private theorem balanced_split (b : Bool) (f : Nat → Expr) (hn : 1 < n) :
    balanced b n f = merge b (balanced b (n / 2) f)
      (balanced b (n - n / 2) (fun i => f (n / 2 + i))) := by
  rw [balanced, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem eval_merge (ρ : Nat → Bool) (b : Bool) (x y : Expr) :
    (merge b x y).eval ρ = b ↔ x.eval ρ = b ∧ y.eval ρ = b := by
  cases b <;> simp [merge, Expr.eval]

private theorem eval_balanced (ρ : Nat → Bool) (b : Bool) (n : Nat) (f : Nat → Expr) :
    (balanced b n f).eval ρ = b ↔ ∀ i, i < n → (f i).eval ρ = b := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    rcases show n = 0 ∨ n = 1 ∨ 1 < n by omega with rfl | rfl | hn
    · simp [balanced_zero, Expr.eval]
    · simp [balanced_one, Nat.lt_one_iff]
    rw [balanced_split b f hn, eval_merge, ih (n / 2) (by omega), ih (n - n / 2) (by omega)]
    constructor
    · rintro ⟨hl, hr⟩ i hi
      by_cases h : i < n / 2
      · exact hl i h
      · simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt h)] using hr (i - n / 2) (by omega)
    · exact fun hf => ⟨fun i hi => hf i (by omega), fun i hi => hf _ (by omega)⟩

theorem eval_anyTree (ρ : Nat → Bool) (n : Nat) (f : Nat → Expr) :
    (anyTree n f).eval ρ = true ↔ ∃ i, i < n ∧ (f i).eval ρ = true := by
  have h : (anyTree n f).eval ρ = false ↔ ∀ i, i < n → (f i).eval ρ = false :=
    eval_balanced ρ false n f
  constructor
  · intro ha
    apply Decidable.byContradiction
    intro he
    have hf := h.mpr (fun i hi => Bool.eq_false_iff.mpr (fun hv => he ⟨i, hi, hv⟩))
    simp [ha] at hf
  · rintro ⟨i, hi, hv⟩
    rw [← Bool.not_eq_false]
    intro hf
    have := h.mp hf i hi
    simp [hv] at this

theorem eval_allTree (ρ : Nat → Bool) (n : Nat) (f : Nat → Expr) :
    (allTree n f).eval ρ = true ↔ ∀ i, i < n → (f i).eval ρ = true :=
  eval_balanced ρ true n f

private theorem nodes_merge (b : Bool) (x y : Expr) :
    nodes (merge b x y) = nodes x + nodes y + 1 := by cases b <;> rfl

private theorem nodes_balanced_eq (b : Bool) (n : Nat) (f : Nat → Expr) :
    nodes (balanced b n f) = ((List.range n).map fun i => nodes (f i)).sum +
      (if n = 0 then 1 else n - 1) := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    rcases show n = 0 ∨ n = 1 ∨ 1 < n by omega with rfl | rfl | hn
    · simp [balanced_zero, nodes]
    · simp [balanced_one, List.range_succ]
    have hr := List.range_add (n := n / 2) (m := n - n / 2)
    rw [Nat.add_sub_of_le (show n / 2 ≤ n by omega)] at hr
    rw [balanced_split b f hn, nodes_merge, ih (n / 2) (by omega), ih (n - n / 2) (by omega),
      hr, List.map_append, List.sum_append, List.map_map]
    simp only [Function.comp_def, ite_eq_right (show n ≠ 0 by omega),
      ite_eq_right (show n / 2 ≠ 0 by omega), ite_eq_right (show n - n / 2 ≠ 0 by omega)]
    omega

theorem nodes_anyTree_eq (n : Nat) (f : Nat → Expr) :
    nodes (anyTree n f) = ((List.range n).map fun i => nodes (f i)).sum +
      (if n = 0 then 1 else n - 1) := nodes_balanced_eq false n f

theorem nodes_allTree_eq (n : Nat) (f : Nat → Expr) :
    nodes (allTree n f) = ((List.range n).map fun i => nodes (f i)).sum +
      (if n = 0 then 1 else n - 1) := nodes_balanced_eq true n f

private theorem nodes_balanced (b : Bool) (hf : ∀ i, i < n → nodes (f i) ≤ s) :
    nodes (balanced b n f) ≤ n * (s + 1) + 1 := by
  have hs : ((List.range n).map fun i => nodes (f i)).sum ≤ n * s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Nat.succ_mul]
      exact Nat.add_le_add (ih (fun i hi => hf i (by omega))) (hf n (by omega))
  rw [nodes_balanced_eq, Nat.mul_succ]
  split <;> omega

theorem nodes_anyTree (hf : ∀ i, i < n → nodes (f i) ≤ s) :
    nodes (anyTree n f) ≤ n * (s + 1) + 1 := nodes_balanced false hf

theorem nodes_allTree (hf : ∀ i, i < n → nodes (f i) ≤ s) :
    nodes (allTree n f) ≤ n * (s + 1) + 1 := nodes_balanced true hf

private theorem depth_merge (b : Bool) (x y : Expr) :
    (merge b x y).depth = max x.depth y.depth + 1 := by cases b <;> rfl

private theorem depth_balanced (b : Bool) (hn : n ≤ 2 ^ h)
    (hf : ∀ i, i < n → (f i).depth ≤ d) : (balanced b n f).depth ≤ d + h := by
  induction n using Nat.strongRecOn generalizing f h with
  | ind n ih =>
    rcases show n = 0 ∨ n = 1 ∨ 1 < n by omega with rfl | rfl | hn'
    · simp [balanced_zero, Expr.depth]
    · rw [balanced_one]
      exact Nat.le_trans (hf 0 (by decide)) (Nat.le_add_right _ _)
    cases h with
    | zero => rw [Nat.pow_zero] at hn; omega
    | succ h =>
      rw [Nat.pow_succ] at hn
      rw [balanced_split b f hn', depth_merge, ← Nat.add_assoc]
      apply Nat.succ_le_succ
      apply Nat.max_le.mpr
      constructor
      · exact ih (n / 2) (by omega) (by omega) (fun i hi => hf i (by omega))
      · exact ih (n - n / 2) (by omega) (by omega) (fun i hi => hf _ (by omega))

theorem depth_anyTree_of_le (hn : n ≤ 2 ^ h) (hf : ∀ i, i < n → (f i).depth ≤ d) :
    (anyTree n f).depth ≤ d + h := depth_balanced false hn hf

theorem depth_allTree_of_le (hn : n ≤ 2 ^ h) (hf : ∀ i, i < n → (f i).depth ≤ d) :
    (allTree n f).depth ≤ d + h := depth_balanced true hn hf

theorem depth_anyTree (hf : ∀ i, i < n → (f i).depth ≤ d) :
    (anyTree n f).depth ≤ d + (n.log2 + 1) :=
  depth_anyTree_of_le (Nat.le_of_lt Nat.lt_log2_self) hf

theorem depth_allTree (hf : ∀ i, i < n → (f i).depth ≤ d) :
    (allTree n f).depth ≤ d + (n.log2 + 1) :=
  depth_allTree_of_le (Nat.le_of_lt Nat.lt_log2_self) hf

#print axioms eval_anyTree
#print axioms eval_allTree
#print axioms nodes_anyTree_eq
#print axioms nodes_allTree_eq
#print axioms nodes_anyTree
#print axioms nodes_allTree
#print axioms depth_anyTree_of_le
#print axioms depth_allTree_of_le
#print axioms depth_anyTree
#print axioms depth_allTree

end CCV.Encoding
