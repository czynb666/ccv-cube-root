import CCV.Four.Bounds
import CCV.Four.Products

namespace CCV.Four

open CCV.Capacity

variable {xs ys us vs : List Rat} {n : Nat} {w v : Fin n → Rat} {x y : Rat}

/-- The capacity port only asks for an upper bound on the final product.
The exact equality is retained for the mixed-certificate port. -/
structure Conserved (xs ys : List Rat) : Prop where
  products : Products xs ys
  total_eq : product ys = product xs
  input_pos : ∀ x ∈ xs, 0 < x
  output_pos : ∀ y ∈ ys, 0 < y

namespace Conserved

theorem perm (h : Conserved xs ys) (p : xs.Perm us) (q : ys.Perm vs) : Conserved us vs :=
  ⟨products_perm h.products p q, by rw [← product_perm q, h.total_eq, product_perm p],
    fun _ hi => h.input_pos _ (p.mem_iff.mpr hi), fun _ hi => h.output_pos _ (q.mem_iff.mpr hi)⟩

theorem append (h : Conserved xs ys) (k : Conserved us vs) :
    Conserved (xs ++ us) (ys ++ vs) := by
  refine ⟨products_append h.products k.products (fun _ hi => Rat.le_of_lt (h.input_pos _ hi))
    (fun _ hi => Rat.le_of_lt (h.output_pos _ hi)) (fun _ hi => Rat.le_of_lt (k.input_pos _ hi))
    (fun _ hi => Rat.le_of_lt (k.output_pos _ hi)), ?_, ?_, ?_⟩
  · rw [product_append, product_append, h.total_eq, k.total_eq]
  · intro x hx; exact (List.mem_append.mp hx).elim (h.input_pos x) (k.input_pos x)
  · intro y hy; exact (List.mem_append.mp hy).elim (h.output_pos y) (k.output_pos y)

theorem refl (h : ∀ x ∈ xs, 0 < x) : Conserved xs xs := by
  induction xs with
  | nil => exact ⟨⟨rfl, Rat.le_refl, fun _ _ lo hi => False.elim ((Nat.not_lt_zero _) hi)⟩,
      rfl, h, h⟩
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp h
    have one : Conserved [x] [x] := by
      refine ⟨⟨rfl, Rat.le_refl, ?_⟩, rfl, by simpa, by simpa⟩
      intro ws _ lo hi
      change ws.length < 1 at hi
      omega
    exact one.append (ih ht)

/-- In particular, choose a descending permutation of the output.
Even a non-maximal selection is bounded by the same elementary sum. -/
theorem leading (h : Conserved xs ys) (q : ys.Perm vs) {k : Nat} (hk : k ≤ xs.length) :
    product (vs.take k) ≤ elem k xs := by
  cases k with
  | zero => rw [List.take_zero, product, elem]; exact Rat.le_refl
  | succ k =>
    have p := (h.perm (.refl _) q).products
    have e : (vs.take (k+1)).length = k+1 := by rw [List.length_take, p.length]; omega
    have t := p.bound (List.take_sublist (k+1) vs) (by rw [e]; omega)
    rwa [e] at t

theorem two {u v : Rat} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hul : u ≤ x + y) (hvl : v ≤ x + y) (he : u * v = x * y) :
    Conserved [x,y] [u,v] := by
  have eq : product [u,v] = product [x,y] := by simp only [product, Rat.mul_one, he]
  refine ⟨⟨rfl, by rw [eq]; exact Rat.le_refl, ?_⟩, eq, by simp [hx, hy], by simp [hu, hv]⟩
  intro ws hs lo hi
  change ws.length < 2 at hi
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (show ws.length = 1 by omega)
  have hz := List.singleton_sublist.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  simp only [List.length_singleton, product, elem, Rat.mul_one, Rat.zero_add]
  grind

theorem parallel (hx : 0 < x) (hy : 0 < y) : Conserved [x,y] [x + y, x * y / (x + y)] := by
  have hp : 0 < x + y := by grind
  have hq : 0 < x * y / (x + y) := by
    rw [Rat.div_def]; exact Rat.mul_pos (Rat.mul_pos hx hy) (Rat.inv_pos.mpr hp)
  have he := Rat.div_mul_cancel (a := x * y) (Rat.ne_of_gt hp)
  apply two hx hy hp hq Rat.le_refl _ (by rw [Rat.mul_comm, he])
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [he]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (by grind : x ≤ x + y) (Rat.le_of_lt hy))
    (Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt hp))

end Conserved

def slots (w : Fin n → Rat) : List Rat := [a w, b w]

theorem Full.slots_pos (hw : Full w) : ∀ x ∈ slots w, 0 < x := by
  simp [slots, hw.a_pos, hw.b_pos]

theorem split_full (hw : Full w) (i : Fin n) :
    Conserved (slots w) [r w i, delta w / r w i] := by
  have h : 0 < delta w / r w i := by
    rw [Rat.div_def]; exact Rat.mul_pos hw.delta_pos (Rat.inv_pos.mpr (hw.r_pos i))
  have ha : a w ≤ a w + b w := by have := hw.b_pos; grind
  apply Conserved.two hw.a_pos hw.b_pos (hw.r_pos i) h
    (Rat.le_trans (r_le_a w i) ha) (Rat.le_trans (hw.div_le_a i) ha)
  rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt (hw.r_pos i)), hw.ab]

theorem full_atom (hw : Full w) (i : Fin n) (hx : 0 < x) :
    Conserved (slots w ++ [x]) ((x + r w i) :: slots (atomK w i x)) := by
  have hk := hw.atomK i hx
  have hm := atomDen_pos hw i hx
  have ht := hw.atomK_total i hx
  refine ⟨products_three (Rat.le_of_lt hw.a_pos) (Rat.le_of_lt hw.b_pos) (Rat.le_of_lt hx)
    (Rat.le_of_lt hm) (Rat.le_of_lt hk.b_pos) hk.b_le_a (Rat.add_le_add_left.mpr (r_le_a w i))
    (hw.atomK_max i hx) (hw.atomK_pair i hx) (hw.atomK_product_le i hx) ht, ?_, ?_, ?_⟩
  · simp only [slots, List.cons_append, List.nil_append, product]; grind
  · simp [slots, hw.a_pos, hw.b_pos, hx]
  · exact List.forall_mem_cons.mpr ⟨hm, hk.slots_pos⟩

theorem full_full (hw : Full w) (hv : Full v) :
    Conserved (slots w ++ slots v) (slots (plus w v) ++ slots (twoK w v)) := by
  have hj := hw.plus hv
  have hk := hw.twoK hv
  have ht := hw.twoK_total hv
  refine ⟨products_four (Rat.le_of_lt hw.a_pos) (Rat.le_of_lt hw.b_pos) (Rat.le_of_lt hv.a_pos)
    (Rat.le_of_lt hv.b_pos) hj.b_pos (Rat.le_of_lt hk.b_pos) hj.b_le_a hk.b_le_a
    (hw.twoK_max hv) (hw.plus_max hv) (hw.plus_product_le hv) (hw.b_superadd hv)
    (hw.twoK_triple hv) ht, ?_, ?_, ?_⟩
  · simp only [slots, List.cons_append, List.nil_append, product]; grind
  · intro z hz; exact (List.mem_append.mp hz).elim (hw.slots_pos z) (hv.slots_pos z)
  · intro z hz; exact (List.mem_append.mp hz).elim (hj.slots_pos z) (hk.slots_pos z)

#print axioms Conserved.leading
#print axioms Conserved.parallel
#print axioms split_full
#print axioms full_atom
#print axioms full_full

end CCV.Four
