import CCV.Capacity.Products
import CCV.Capacity.Transport

namespace CCV.Four

open CCV.Capacity

variable {xs ys us vs ws : List Rat}

private theorem elem_nonneg (h : ∀ x ∈ xs, 0 ≤ x) (i : Nat) : 0 ≤ elem i xs := by
  induction xs generalizing i with
  | nil => cases i with
    | zero => exact (by decide : (0 : Rat) ≤ 1)
    | succ i => exact Rat.le_refl
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp h
    cases i with
    | zero => exact (by decide : (0 : Rat) ≤ 1)
    | succ i =>
      rw [elem]
      have := ih ht (i+1)
      have := Rat.mul_nonneg hx (ih ht i)
      grind

/-- A single term of the convolution suffices, including empty selections. -/
theorem elem_append_term (h : ∀ x ∈ xs ++ us, 0 ≤ x) (i j : Nat) :
    elem i xs * elem j us ≤ elem (i+j) (xs ++ us) := by
  induction xs generalizing i with
  | nil =>
    rw [List.nil_append] at h ⊢
    cases i with
    | zero => rw [Nat.zero_add, elem, Rat.one_mul]; exact Rat.le_refl
    | succ i => rw [elem, Rat.zero_mul]; exact elem_nonneg h _
  | cons x xs ih =>
    rw [List.cons_append] at h ⊢
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp h
    have s := ih ht i
    cases i with
    | zero =>
      rw [Nat.zero_add, elem, Rat.one_mul] at s ⊢
      cases j with
      | zero => rw [elem, elem]; exact Rat.le_refl
      | succ j =>
        rw [elem]
        have := Rat.mul_nonneg hx (elem_nonneg ht j)
        grind
    | succ i =>
      rw [Nat.succ_add] at s ⊢
      rw [elem, elem, Rat.add_mul, Rat.mul_assoc]
      exact Rat.le_trans (Rat.add_le_add_right.mpr s)
        (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left (ih ht i) hx))

theorem product_append (xs us : List Rat) : product (xs ++ us) = product xs * product us := by
  induction xs with
  | nil => rw [List.nil_append, product, Rat.one_mul]
  | cons x xs ih => rw [List.cons_append, product, ih, product, Rat.mul_assoc]

private theorem split_selection (s : ws.Sublist (ys ++ vs)) :
    ∃ ls rs, ws = ls ++ rs ∧ ls.Sublist ys ∧ rs.Sublist vs := by
  induction ys generalizing ws with
  | nil => exact ⟨[], ws, rfl, .slnil, s⟩
  | cons y ys ih =>
    rw [List.cons_append] at s
    cases s with
    | cons _ t =>
      obtain ⟨ls, rs, rfl, hl, hr⟩ := ih t
      exact ⟨ls, rs, rfl, .cons y hl, hr⟩
    | cons_cons _ t =>
      obtain ⟨ls, rs, rfl, hl, hr⟩ := ih t
      exact ⟨y :: ls, rs, rfl, .cons_cons y hl, hr⟩

private theorem all_bound (h : Products xs ys) (s : ws.Sublist ys) :
    product ws ≤ elem ws.length xs := by
  cases ws with
  | nil => rw [List.length_nil, product, elem]; exact Rat.le_refl
  | cons w ws => exact h.bound s (Nat.succ_pos _)

private theorem sub_product_nonneg (h : ∀ x ∈ xs, 0 ≤ x) (s : ws.Sublist xs) :
    0 ≤ product ws := by
  rw [← elem_full]
  exact elem_nonneg (fun x hx => h x (s.subset hx)) _

/-- Independent directions combine at arbitrary lengths, with no global sorting. -/
theorem products_append (h : Products xs ys) (g : Products us vs)
    (hx : ∀ x ∈ xs, 0 ≤ x) (hy : ∀ y ∈ ys, 0 ≤ y)
    (hu : ∀ u ∈ us, 0 ≤ u) (hv : ∀ v ∈ vs, 0 ≤ v) :
    Products (xs ++ us) (ys ++ vs) := by
  have len : (ys ++ vs).length = (xs ++ us).length := by
    rw [List.length_append, List.length_append, h.length, g.length]
  have nn : ∀ z ∈ xs ++ us, 0 ≤ z := by
    intro z hz
    exact (List.mem_append.mp hz).elim (hx z) (hu z)
  have bound (ws : List Rat) (s : ws.Sublist (ys ++ vs)) :
      product ws ≤ elem ws.length (xs ++ us) := by
    obtain ⟨ls, rs, rfl, hl, hr⟩ := split_selection s
    have pl := Rat.le_trans (sub_product_nonneg hy hl) (all_bound h hl)
    have pr := sub_product_nonneg hv hr
    rw [product_append, List.length_append]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (all_bound h hl) pr)
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (all_bound g hr) pl)
        (elem_append_term nn _ _))
  refine ⟨len, ?_, fun ws s _ _ => bound ws s⟩
  have t := bound (ys ++ vs) (.refl _)
  rw [len, elem_full] at t
  exact t

theorem product_perm (p : xs.Perm ys) : product xs = product ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => rw [product, product, ih]
  | swap x y xs => simp only [product]; grind
  | trans _ _ ih jh => exact ih.trans jh

private theorem perm_selection (p : ys.Perm vs) (s : ws.Sublist vs) :
    ∃ ts, ts.Sublist ys ∧ ws.Perm ts := by
  induction p generalizing ws with
  | nil => exact ⟨ws, s, .refl _⟩
  | cons x _ ih =>
    cases s with
    | cons _ t =>
      obtain ⟨ts, ht, q⟩ := ih t
      exact ⟨ts, .cons x ht, q⟩
    | cons_cons _ t =>
      obtain ⟨ts, ht, q⟩ := ih t
      exact ⟨x :: ts, .cons_cons x ht, .cons _ q⟩
  | swap x y xs =>
    cases s with
    | cons _ t => cases t with
      | cons _ u => exact ⟨_, .cons y (.cons x u), .refl _⟩
      | cons_cons _ u => exact ⟨_, .cons_cons y (.cons x u), .refl _⟩
    | cons_cons _ t => cases t with
      | cons _ u => exact ⟨_, .cons y (.cons_cons x u), .refl _⟩
      | cons_cons _ u => exact ⟨_, .cons_cons y (.cons_cons x u), .swap ..⟩
  | trans _ _ ih jh =>
    obtain ⟨ts, ht, q⟩ := jh s
    obtain ⟨ls, hl, r⟩ := ih ht
    exact ⟨ls, hl, q.trans r⟩

/-- Relabel input and output occurrences independently, including repeated values. -/
theorem products_perm (h : Products xs ys) (p : xs.Perm us) (q : ys.Perm vs) :
    Products us vs := by
  have k := h.permute p
  refine ⟨q.length_eq.symm.trans k.length, ?_, ?_⟩
  · rw [← product_perm q]; exact k.total
  · intro ws s hp _
    obtain ⟨ts, ht, r⟩ := perm_selection q s
    rw [product_perm r, r.length_eq]
    exact k.bound ht (by rwa [← r.length_eq])

#print axioms elem_append_term
#print axioms product_append
#print axioms product_perm
#print axioms products_append
#print axioms products_perm

end CCV.Four
