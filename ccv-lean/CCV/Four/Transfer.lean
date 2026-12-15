import CCV.Four.Ports
import CCV.Lift.PlaneSlots

namespace CCV.Four

open CCV.Lift

variable {n : Nat} {V : Type} {A : Mixed.Ops n V} {e : Rat → V}
  {xs ys zs : List Rat} {w : Fin n → Rat}

/-- Laws only on scalar multiples of the identity. No comparison or
certificate property is assumed of the ambient matrix implementation. -/
structure ScalarMap (A : Mixed.Ops n V) (e : Rat → V) : Prop where
  num : ∀ k : Nat, A.num k = e k
  add : ∀ x y, A.add (e x) (e y) = e (x+y)
  mul : ∀ x y, A.scale (e x) (e y) = e (x*y)
  mono : ∀ {x y}, x ≤ y → A.le (e x) (e y)
  nonzero : ∀ {x}, 0 < x → e x ≠ e 0

namespace ScalarMap

theorem positive (s : ScalarMap A e) {x} (hx : 0 < x) : A.positive (e x) := by
  unfold Mixed.Ops.positive Mixed.Ops.I
  rw [s.num, s.num, s.mul]
  exact ⟨congrArg e (Rat.mul_one x), s.mono (Rat.le_of_lt hx), s.nonzero hx⟩

theorem map_pos (s : ScalarMap A e) (p : ∀ x ∈ xs, 0 < x) :
    ∀ u ∈ xs.map e, A.positive u := by
  intro u hu
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
  exact s.positive (p x hx)

theorem product (s : ScalarMap A e) (xs : List Rat) :
    A.product (xs.map e) = e (Capacity.product xs) := by
  induction xs with
  | nil => exact s.num 1
  | cons x xs ih => rw [List.map_cons, Mixed.Ops.product, ih, s.mul, Capacity.product]

theorem elem (s : ScalarMap A e) (xs : List Rat) (k : Nat) :
    A.elem k (xs.map e) = e (Capacity.elem k xs) := by
  induction xs generalizing k with
  | nil => cases k with
    | zero => exact s.num 1
    | succ k => exact s.num 0
  | cons x xs ih => cases k with
    | zero => exact s.num 1
    | succ k =>
      rw [List.map_cons, Mixed.Ops.elem, ih, ih, s.mul, s.add, Capacity.elem]

theorem products (s : ScalarMap A e) (h : Conserved xs ys) :
    Mixed.Products A (xs.map e) (ys.map e) := by
  refine ⟨by rw [s.product, s.product, h.total_eq], ?_⟩
  intro us sub lo hi
  obtain ⟨ws, hw, rfl⟩ := List.sublist_map_iff.mp sub
  simp only [List.length_map] at lo hi ⊢
  rw [s.product, s.elem]
  exact s.mono (h.products.part ws hw lo hi)

theorem paired (s : ScalarMap A e) (g : Growth xs ys) :
    Mixed.Paired A (xs.map e) (ys.map e) := by
  induction g with
  | nil => exact .nil
  | cons _ lo hi _ ih =>
    exact .cons (s.mono lo) (by rw [s.num, s.add]; exact s.mono hi) ih

theorem small (s : ScalarMap A e) (p : ∀ x ∈ xs, 0 < x) (h : Capacity.Small xs) :
    Mixed.Small A (xs.map e) := by
  intro u hu
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
  exact ⟨s.positive (p x hx), by rw [s.num]; exact s.mono (h x hx).2⟩

theorem update (s : ScalarMap A e) (h : Conserved xs ys) (g : Growth ys zs)
    (lo : 1 ≤ xs.length) (hi : xs.length ≤ 4) : Mixed.Update A (xs.map e) (zs.map e) := by
  exact ⟨ys.map e, by simpa, by simpa, by simpa using h.products.length,
    s.map_pos h.output_pos, s.products h, s.paired g, s.map_pos g.output_pos⟩

theorem four_update (s : ScalarMap A e) (hn : 3 ≤ n) {u v : Wire n} (hu : u.Valid) (hv : v.Valid) :
    Mixed.Update A ((u.losses ++ v.losses).map e)
      (((u.lower v).correct.losses ++ (u.upper v).correct.losses).map e) := by
  obtain ⟨hm, hj⟩ := Wire.fork_valid hn hu hv
  have gm := (Wire.correct_spec (by omega) hm).2
  have gj := (Wire.correct_spec (by omega) hj).2
  exact s.update (Wire.four hn hu hv) (gm.append gj)
    (by simp [Wire.length hu, Wire.length hv]) (by simp [Wire.length hu, Wire.length hv])

theorem ideal (s : ScalarMap A e) (h : Conserved xs ys) {cs ds : List (Mixed.Ticket n V)}
    (input : A.collect cs = xs.map e) (output : A.collect ds = ys.map e)
    (form : ∀ d ∈ ds, Mixed.Formed A d) : Mixed.Ideal A cs ds :=
  ⟨by rw [input, output]; exact s.products h, form⟩

theorem cone (s : ScalarMap A e) (hw : Full w) (E : Fin n → V) :
    A.cone E (A.scale (A.inv A.sigma) ((List.finRange n).foldl
      (fun z i => A.add z (A.scale (e (w i)) (E i))) (A.num 0))) := by
  obtain ⟨_, i, j, hij, hi, hj⟩ := (full_iff w).mp hw
  refine ⟨fun k => e (w k), ?_, ⟨i, j, hij, s.positive hi, s.positive hj⟩, rfl⟩
  intro k
  by_cases hp : 0 < w k
  · exact .inr (s.positive hp)
  · have := hw.nonneg k
    left
    change e (w k) = A.num 0
    rw [show w k = 0 by grind]
    exact (s.num 0).symm

private theorem max_fold
    (max : ∀ x y, A.max (e x) (e y) = e (if x ≤ y then y else x))
    (ell : Fin n → V) (he : ∀ i, ell i = e (r w i))
    (is : List (Fin n)) (x : Rat) (hx : x ≤ a w) :
    ∃ y, is.foldl (fun z i => A.max z (ell i)) (e x) = e y ∧
      x ≤ y ∧ y ≤ a w ∧ ∀ i ∈ is, r w i ≤ y := by
  induction is generalizing x with
  | nil => exact ⟨x, rfl, Rat.le_refl, hx, by simp⟩
  | cons i is ih =>
    let z := if x ≤ r w i then r w i else x
    have hz : z ≤ a w := by unfold z; split; exact r_le_a w i; exact hx
    obtain ⟨y, eq, lo, hi, tail⟩ := ih z hz
    have hz' : x ≤ z ∧ r w i ≤ z := by unfold z; split <;> grind
    rw [List.foldl_cons, he, max]
    exact ⟨y, eq, Rat.le_trans hz'.1 lo, hi,
      List.forall_mem_cons.mpr ⟨Rat.le_trans hz'.2 lo, tail⟩⟩

/-- Converting a full certificate requires its compression and determinant
formulas, but neither a slot equality nor a product inequality. -/
theorem full_slots (s : ScalarMap A e) (hw : Full w)
    (max : ∀ x y, A.max (e x) (e y) = e (if x ≤ y then y else x))
    (inv : ∀ x, 0 < x → A.inv (e x) = e x⁻¹)
    {ell : Fin n → V → V} {c : V} (he : ∀ i, ell i c = e (r w i)) (hd : A.delta c = e (delta w)) :
    A.fullSlots ell c = (slots w).map e := by
  obtain ⟨y, eq, _, hy, h⟩ := max_fold (A := A) (e := e) (w := w) max
    (fun i => ell i c) he (List.finRange n) 0
    (Rat.le_of_lt hw.a_pos)
  obtain ⟨i, hi⟩ := hw.exists_max
  have k := h i (List.mem_finRange i)
  rw [hi] at k
  rw [show y = a w by grind] at eq
  have h0 : A.num 0 = e 0 := s.num 0
  simp only [Mixed.Ops.fullSlots, h0, eq, hd, inv _ hw.a_pos, s.mul, slots, b, Rat.div_def,
    List.map_cons, List.map_nil]

#print axioms products
#print axioms paired
#print axioms four_update
#print axioms ideal
#print axioms cone
#print axioms full_slots

end ScalarMap

end CCV.Four
