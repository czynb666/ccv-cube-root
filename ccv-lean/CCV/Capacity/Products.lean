import CCV.Capacity.Sweep

namespace CCV.Capacity

open CCV.Prefix

variable {M a b l : Nat} {xs ys : List Rat} {as : List Nat}

def product : List Rat → Rat
  | [] => 1
  | x :: xs => x * product xs

def elem : Nat → List Rat → Rat
  | 0, _ => 1
  | _+1, [] => 0
  | l+1, x::xs => elem (l+1) xs + x * elem l xs

/-- Leading products with positional choices, including the final product.
No presorting of the ideal outputs or distinctness of values is required. -/
structure Products (xs ys : List Rat) : Prop where
  length : ys.length = xs.length
  total : product ys ≤ product xs
  part : ∀ ws : List Rat, ws.Sublist ys → 0 < ws.length → ws.length < xs.length →
    product ws ≤ elem ws.length xs

inductive Cover (M : Nat) : List Rat → List Nat → Prop where
  | nil : Cover M [] []
  | cons {x : Rat} {a : Nat} {xs : List Rat} {as : List Nat} :
      0 ≤ x → x ≤ cap M a → Cover M xs as → Cover M (x::xs) (a::as)

theorem Cover.length (h : Cover M xs as) : xs.length = as.length := by
  induction h <;> simp_all

private theorem elem_above (xs : List Rat) (h : xs.length < l) : elem l xs = 0 := by
  induction xs generalizing l with
  | nil => cases l with
    | zero => contradiction
    | succ => rfl
  | cons x xs ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      simp only [List.length_cons] at h
      rw [elem, ih (by omega), ih (l := l) (by omega), Rat.mul_zero, Rat.add_zero]

theorem elem_full (xs : List Rat) : elem xs.length xs = product xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, elem, elem_above xs (Nat.lt_succ_self _), Rat.zero_add, ih, product]

theorem Products.bound (h : Products xs ys) {ws : List Rat} (sub : ws.Sublist ys)
    (hl : 0 < ws.length) : product ws ≤ elem ws.length xs := by
  by_cases hs : ws.length < xs.length
  · exact h.part ws sub hl hs
  have he : ws = ys := sub.eq_of_length_le (by rw [h.length]; omega)
  rw [he, h.length, elem_full]
  exact h.total

def weight (M l a : Nat) : Rat := (2 * (M : Rat)) ^ l * beta M ^ a

theorem weight_mono (M l : Nat) (h : a ≤ b) : weight M l a ≤ weight M l b :=
  Rat.mul_le_mul_of_nonneg_left (pow_mono h)
    (Rat.pow_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg))

theorem weight_pos (hM : 0 < M) (l a : Nat) : 0 < weight M l a :=
  Rat.mul_pos (Rat.pow_pos (Rat.mul_pos (by decide) (Rat.natCast_pos.mpr hM))) (beta_pow_pos M a)

theorem weight_one (M a : Nat) : weight M 1 a = cap M a := by
  rw [weight, cap, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]

theorem weight_cons (M l a b : Nat) : weight M (l+1) (a+b) = cap M a * weight M l b := by
  rw [weight, weight, cap, Rat.pow_succ, ratPow_add]
  grind

private def mass (M l : Nat) : List Nat → Rat
  | [] => 0
  | i :: is => weight M l i + mass M l is

private theorem mass_add (M l a : Nat) (is js : List Nat) :
    mass M (l+1) (is.map (a+·) ++ js) = mass M (l+1) js + cap M a * mass M l is := by
  induction is with
  | nil => simp only [List.map_nil, List.nil_append, mass, Rat.mul_zero, Rat.add_zero]
  | cons i is ih =>
    rw [List.map_cons, List.cons_append, mass, weight_cons, ih, mass, Rat.mul_add]
    grind

private theorem mass_nonneg (hM : 0 < M) (l : Nat) (is : List Nat) : 0 ≤ mass M l is := by
  induction is with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    have := Rat.le_of_lt (weight_pos hM l i)
    rw [mass]
    grind

private theorem elem_mass (hM : 0 < M) (cov : Cover M xs as) (l : Nat) :
    elem l xs ≤ mass M l (selections l as) := by
  induction cov generalizing l with
  | nil =>
    cases l with
    | zero => simp only [elem, selections, mass, weight, Rat.pow_zero, Rat.mul_one, Rat.add_zero]; exact Rat.le_refl
    | succ => exact Rat.le_refl
  | @cons x a xs as hx h _ ih =>
    cases l with
    | zero => simp only [elem, selections, mass, weight, Rat.pow_zero, Rat.mul_one, Rat.add_zero]; exact Rat.le_refl
    | succ l =>
      rw [elem, selections, mass_add]
      exact Rat.le_trans (Rat.add_le_add_right.mpr (ih (l+1)))
        (Rat.add_le_add_left.mpr (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (ih l) hx)
          (Rat.mul_le_mul_of_nonneg_right h (mass_nonneg hM _ _))))

private theorem tail_mass (M l A : Nat) {is : List Nat}
    (ub : ∀ v ∈ is, v ≤ A) : mass M l is ≤ (is.length : Rat) * weight M l A := by
  induction is with
  | nil => rw [mass, List.length_nil]; grind
  | cons i is ih =>
    obtain ⟨hi, hs⟩ := List.forall_mem_cons.mp ub
    have := weight_mono M l hi
    have := ih hs
    rw [mass, List.length_cons, Rat.natCast_add]
    grind

private theorem stretch (M l a b : Nat) : weight M l a * beta M ^ b = weight M l (a+b) := by
  rw [weight, weight, ratPow_add, Rat.mul_assoc]

private theorem mass_bound (hM : 8 ≤ M) (l A t : Nat) {is : List Nat}
    (short : is.length ≤ 5) (gap : ∀ v ∈ is, v+t ≤ A) :
    mass M l (A::is) ≤ weight M l (A + cut M t 5 + 1) := by
  have hp : 0 < M := by omega
  cases is with
  | nil => rw [mass, mass, Rat.add_zero]; exact weight_mono _ _ (by omega)
  | cons i is =>
    have ht : t ≤ A := Nat.le_trans (Nat.le_add_left t i) (gap i (.head _))
    have tail := tail_mass M l (A-t) (is := i::is) (fun v hv => by have := gap v hv; omega)
    have w := Rat.le_of_lt (weight_pos hp l (A-t))
    have h5 : mass M l (i::is) ≤ 5 * weight M l (A-t) :=
      Rat.le_trans tail (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr short) w)
    have hn := (cut_spec (t := t) hM (Nat.le_refl 5)).2.1
    unfold Fits at hn
    have h := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (Rat.not_le.mp hn)) w
    rw [Rat.mul_add, stretch, stretch, ← Nat.add_assoc, Nat.sub_add_cancel ht,
      ← Nat.add_assoc, Rat.mul_comm (weight M l (A-t))] at h
    rw [mass]
    exact Rat.le_trans (Rat.add_le_add_left.mpr h5) h

/-- The largest input monomial plus at most five smaller ones fits just
one grid step beyond the discrete cut, including the full-product case. -/
theorem elem_bound (hM : 8 ≤ M) (cov : Cover M xs as) (ord : as.Pairwise (· ≥ ·))
    (small : as.length ≤ 4) (hl : 0 < l) (hle : l ≤ as.length) :
    elem l xs ≤ weight M l ((as.take l).sum + edge (cuts M as) l + 1) := by
  obtain ⟨tail, eq, short, ha⟩ := selection_shape M ord small hl hle
  apply Rat.le_trans (elem_mass (by omega) cov l)
  rw [eq]
  rcases ha with rfl | ⟨he, gap⟩
  · rw [mass, mass, Rat.add_zero]; exact weight_mono _ _ (by omega)
  · rw [he]; exact mass_bound hM _ _ _ short gap

#print axioms Products.bound
#print axioms elem_bound

end CCV.Capacity
