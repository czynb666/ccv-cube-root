import CCV.Series.Base

namespace CCV.Series

variable {B m i k n : Nat} {g : Nat → Row} {q : Seq} {c c' : Mat}

/-- Least number of doublings for a block covering the first m rows. -/
def rounds (m : Nat) : Nat := if m ≤ 1 then 0 else (m-1).log2 + 1

theorem rounds_spec (m d : Nat) : rounds m ≤ d ↔ m ≤ 2^d := by
  unfold rounds
  split
  · have : 0 < 2^d := Nat.pow_pos (by decide)
    omega
  · change (m-1).log2 < d ↔ _
    rw [Nat.log2_lt (by omega)]
    omega

theorem rounds_cover (m : Nat) : m ≤ 2^rounds m :=
  (rounds_spec m _).mp (Nat.le_refl _)

theorem rounds_upper (hm : 0 < m) : 2^rounds m < 2*m := by
  unfold rounds
  split
  · simp only [Nat.pow_zero]; omega
  · rw [Nat.pow_succ]
    have h := Nat.log2_self_le (n := m-1) (by omega)
    omega

theorem mat_tri (ht : Topo m g) (q : Seq) : Tri m (mat g q) := by
  intro i hi j _ hij
  have h := ht i hi
  unfold mat
  cases e : g i with
  | plus | minus => rfl
  | inv a =>
    rw [e, Row.earlier] at h
    simp only [eye, ite_eq_right (show a ≠ j by omega)]
    decide
  | avg a b =>
    rw [e, Row.earlier] at h
    simp only [eye, ite_eq_right (show a ≠ j by omega), ite_eq_right (show b ≠ j by omega),
      Rat.mul_zero, Rat.add_zero]

private theorem pick (m a : Nat) (x : Seq) :
    rs m (fun j => eye a j * x j) = if a < m then x a else 0 := by
  induction m with
  | zero => simp only [rs_zero, Nat.not_lt_zero, ite_false]
  | succ m ih =>
    rw [rs_succ, ih, eye]
    by_cases h : a = m
    · subst a; simp only [Nat.lt_irrefl, Nat.lt_succ_self, ite_false, ite_true,
        Rat.one_mul, Rat.zero_add]
    · simp only [ite_eq_right h, Rat.zero_mul, Rat.add_zero, show a < m+1 ↔ a < m by omega]

private theorem noTerms (m : Nat) : rs m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ n ih => rw [rs_succ, ih, Rat.add_zero]

def linear (w : Rat) (x : Seq) : Row → Rat
  | .plus | .minus => 0
  | .inv a => -x a
  | .avg a b => mix w (x a) (x b)

/-- Both weighted indicators occur in the sum even when the parents coincide. -/
theorem mat_action (ht : Topo m g) (q x : Seq) (hi : i < m) :
    mv m (mat g q) x i = linear (q i) x (g i) := by
  have h := ht i hi
  unfold mv mat
  cases e : g i with
  | plus | minus => simp only [Rat.zero_mul, noTerms, linear]
  | inv a =>
    rw [e, Row.earlier] at h
    have id (j : Nat) : -(eye a j) * x j = -1 * (eye a j * x j) := by grind
    simp only [id, rs_mul, pick, ite_eq_left (Nat.lt_trans h hi), linear]
    grind
  | avg a b =>
    rw [e, Row.earlier] at h
    simp only [Rat.add_mul, Rat.mul_assoc, rs_add, rs_mul, pick,
      ite_eq_left (Nat.lt_trans h.1 hi), ite_eq_left (Nat.lt_trans h.2 hi), linear, mix]

theorem Rows.constant (hc : Rows B m g q c) (ht : Topo m g) (hi : i < m) :
    c i 0 = 1 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have h := hc i hi
    have he := ht i hi
    cases e : g i with
    | plus | minus =>
      rw [e, Equation] at h
      exact (h 0 (Nat.zero_le _)).trans (by decide)
    | inv a => rw [e, Equation] at h; exact h.1
    | avg a b =>
      rw [e, Row.earlier] at he
      rw [e, Equation] at h
      rw [h 0 (Nat.zero_le _), blend, mix, ih a he.1 (Nat.lt_trans he.1 hi),
        ih b he.2 (Nat.lt_trans he.2 hi)]
      grind

theorem rhs_congr (ht : Topo m g) (h : ∀ j, j < m → Agree n (c j) (c' j))
    (hi : i < m) : rhs g c n i = rhs g c' n i := by
  have he := ht i hi
  unfold rhs
  cases e : g i with
  | plus | minus | avg _ _ => rfl
  | inv a =>
    rw [e, Row.earlier] at he
    apply congrArg (fun x : Rat => -x)
    apply rs_congr
    intro l hl
    rw [h a (Nat.lt_trans he hi) (l+1) hl, h i hi (n-l) (Nat.sub_le n l)]

def col (c : Mat) (k : Nat) : Seq := fun i => c i k

def System (B m : Nat) (g : Nat → Row) (q : Seq) (c : Mat) : Prop :=
  (∀ i, i < m → c i 0 = 1) ∧ ∀ n, n < B → ∀ i, i < m →
    col c (n+1) i = mv m (mat g q) (col c (n+1)) i + rhs g c n i

theorem Rows.system (hc : Rows B m g q c) (ht : Topo m g) : System B m g q c := by
  refine ⟨fun _ hi => hc.constant ht hi, ?_⟩
  intro n hn i hi
  have h := hc i hi
  rw [mat_action ht _ _ hi]
  unfold rhs col
  cases e : g i <;> rw [e, Equation] at h <;> simp only [linear, Rat.zero_add, Rat.add_zero]
  · exact h (n+1) hn
  · exact h (n+1) hn
  · rw [h.2 n hn]; grind
  · exact h (n+1) hn

theorem System.rows (hc : System B m g q c) (ht : Topo m g) : Rows B m g q c := by
  intro i hi
  have h (n : Nat) (hn : n < B) := hc.2 n hn i hi
  simp only [mat_action ht _ _ hi, rhs, col] at h
  have he := ht i hi
  cases e : g i <;> simp only [e, linear, col, Rat.add_zero, Rat.zero_add] at h
  case plus | minus =>
    intro k hk
    cases k with
    | zero => rw [hc.1 i hi]; decide
    | succ n => exact h n hk
  case inv a =>
    refine ⟨hc.1 i hi, fun n hn => ?_⟩
    rw [h n hn]; grind
  case avg a b =>
    rw [e, Row.earlier] at he
    intro k hk
    cases k with
    | zero =>
      rw [hc.1 i hi, blend, mix, hc.1 a (Nat.lt_trans he.1 hi), hc.1 b (Nat.lt_trans he.2 hi)]
      grind
    | succ n => exact h n hk

theorem rows_iff_system (ht : Topo m g) : Rows B m g q c ↔ System B m g q c :=
  ⟨fun h => h.system ht, fun h => h.rows ht⟩

#print axioms rounds_spec
#print axioms mat_tri
#print axioms mat_action
#print axioms rows_iff_system

end CCV.Series
