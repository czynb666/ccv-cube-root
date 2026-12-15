import CCV.Spin.Correction

namespace CCV.Spin.Mixed

open CCV.Ball CCV.Lift.Mixed CCV.Model

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {r : Rat}

theorem below_cases {u w : Val n} (h : Below u w) :
    (ops R).proj u = scalar 0 ∨ (ops R).proj w = scalar 1 ∨ u = w := by
  cases u with
  | bit b =>
    cases w with
    | plane => exact False.elim h
    | bit c =>
      cases b <;> cases c
      · exact .inl rfl
      · exact .inl rfl
      · exact False.elim ((by decide : ¬ true ≤ false) h)
      · exact .inr (.inl rfl)
  | plane v =>
    cases w with
    | bit => exact False.elim h
    | plane t =>
      rcases (Plane.le_iff v t).mp h with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)

theorem inner_self (hn : 2 ≤ n) {S : Mat n} (h : (ops R).projector S) :
    (ops R).inner S S := by
  have hs : jordan S S = S := (compress_I S).symm.trans h
  have sq (u : V) : R.op S (R.op S u) = R.op S u := by rw [← R.op_jordan_self, hs]
  intro A
  change compress S (compress S A) = compress S A
  apply R.op_injective hn; funext u
  simp only [R.op_compress, sq]

theorem inner_zero (T : Mat n) : (ops R).inner (scalar 0) T := by
  intro A
  exact (compress_zero _).trans (compress_zero _).symm

theorem inner_one (S : Mat n) : (ops R).inner S (scalar 1) := by
  intro A; exact congrArg (compress S) (compress_one A)

theorem nested (hn : 2 ≤ n) {u w : Val n} (h : Below u w) :
    (ops R).inner ((ops R).proj u) ((ops R).proj w) := by
  rcases below_cases R h with h0 | h1 | rfl
  · rw [h0]; exact inner_zero R _
  · rw [h1]; exact inner_one R _
  · exact inner_self R hn (proj_pos R hn _)

theorem nested_compl (hn : 2 ≤ n) {u w : Val n} (h : Below u w) :
    (ops R).inner ((ops R).compl ((ops R).proj w)) ((ops R).compl ((ops R).proj u)) := by
  rcases below_cases R h with h0 | h1 | rfl
  · have hI : (ops R).compl ((ops R).proj u) = scalar 1 := by
      rw [h0]; change sub (n := n) (scalar 1) (scalar 0) = scalar 1
      rw [sub_scalar]; congr 1; grind
    rw [hI]; exact inner_one R _
  · have hz : (ops R).compl ((ops R).proj w) = scalar 0 := by
      rw [h1]; change sub (n := n) (scalar 1) (scalar 1) = scalar 0
      rw [sub_scalar, Rat.sub_self]
    rw [hz]; exact inner_zero R _
  · exact inner_self R hn (proj_neg R hn _)

theorem comparison_laws (hn : 2 ≤ n) (hr : 0 < r) : ComparisonLaws (ops R) (scalar r) where
  toOrderLaws := order_laws R hn hr
  nested := nested R hn
  nested_compl := nested_compl R hn
  uncompress := by
    intro s q a c ha hq hc
    obtain ⟨t, ht, rfl⟩ := (positive_iff R).mp hq
    change R.LE (compress s (inv a)) (scl t c) ↔
      R.LE (scl (inv (scalar (n := n) t)).a (pinv c)) a
    rw [inv_scalar]
    exact R.uncompress_support hn ((pd_iff R hn).mp ha) ht hc
  pinv_sum := by
    intro s t c d _ _
    exact pinv_pinv hn (add (pinv c) (pinv d))

#print axioms nested
#print axioms nested_compl
#print axioms comparison_laws

end CCV.Spin.Mixed
