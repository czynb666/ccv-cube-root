import CCV.Spin.Recover

namespace CCV.Spin.Mixed

open CCV.Ball CCV.Model CCV.Lift.Mixed

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {x y : Rat}

theorem pinv_scalar (t : Rat) : pinv (n := n) (scalar t) = scalar t⁻¹ := by
  by_cases h : t = 0
  · rw [h, pinv_zero, show (0 : Rat)⁻¹ = 0 by decide +kernel]
  have e : t * t ≠ 0 := by have := Rat.mul_inv_cancel _ h; grind
  rw [pinv_inv (by rw [det_scalar]; exact e), inv_scalar]

theorem parallel_scalar (x y : Rat) : (ops R).parallel (scalar x) (scalar y) =
    scalar (x⁻¹ + y⁻¹)⁻¹ := by
  change pinv (add (pinv (scalar x)) (pinv (scalar y))) = scalar (n := n) _
  rw [pinv_scalar, pinv_scalar, add_scalar, pinv_scalar]

private theorem parallel_pos (hx : 0 < x) (hy : 0 < y) : (x⁻¹ + y⁻¹)⁻¹ = x*y/(x+y) := by
  have he : x⁻¹ + y⁻¹ = (x+y)/(x*y) := by
    rw [Rat.div_def, Rat.inv_mul_rev]
    have := Rat.mul_inv_cancel _ (Rat.ne_of_gt hx)
    have := Rat.mul_inv_cancel _ (Rat.ne_of_gt hy)
    grind
  rw [he, Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv, Rat.div_def]

theorem bits (b d : Bool) (hx : 0 < x) (hy : 0 < y) :
    (ops R).lower (.bit (b && d)) (bit b x) (bit d y) = bit (b && d) (Four.bitFork b d x y).1 ∧
    (ops R).upper (.bit (b || d)) (bit b x) (bit d y) = bit (b || d) (Four.bitFork b d x y).2 := by
  cases b <;> cases d <;>
    simp only [Ops.lower, Ops.upper, Ops.parallel, Ops.compl, Ops.proj, Ops.I, bit, Four.bitFork,
      Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.false_eq_true,
      ite_true, ite_false, ops, show ((1 : Nat) : Rat) = 1 by decide +kernel,
      show ((0 : Nat) : Rat) = 0 by decide +kernel, compl_one, compl_zero, compress_zero,
      compress_one, pinv_scalar, add_scalar, show (0 : Rat)⁻¹ = 0 by decide +kernel,
      Rat.add_zero, Rat.zero_add, Rat.inv_inv, parallel_pos hx hy, and_self]

theorem loss_bit (b : Bool) (x : Rat) : Ops.loss (N := n) b (bit b x) = scalar x := by
  cases b <;> rfl

theorem packed (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) (b d : Bool) (x y : Rat) :
    (ops R).packed i j b d (bit b x) (bit d y) = plane (Four.Wire.pack i j b d x y) := by
  rw [Ops.packed.eq_def, loss_bit, loss_bit, plane, Four.Wire.pack_tag hij]
  have he := Cone.pack i j b d x y
  rw [sigma_eq R hn, ops_Q, show (ops R).inv (scalar (Four.sigma n)) = scalar (Four.sigma n)⁻¹
    from inv_scalar _]
  cases b <;> cases d <;> obtain ⟨e,f⟩ := Prod.mk.inj he <;> rw [e, f] <;> rfl

theorem split_pair (hn : 2 ≤ n) (s : Plane n) (A B : Mat n) (i : Fin n) :
    (ops R).splitLosses i s ⟨.plane s, A, B⟩ =
      (scalar (Cone.splitLosses i s A B).1, scalar (Cone.splitLosses i s A B).2) := by
  cases s with
  | bot =>
    rw [Ops.splitLosses, delta_eq R hn]
    change (scl (Four.sigma n * det B) (inv (scalar (ellQ i B))), scalar (ellQ i B)) =
      (scalar (n := n) (Four.sigma n * det B / ellQ i B), scalar (ellQ i B))
    rw [inv_scalar, scl_scalar, Rat.div_def]
  | top =>
    rw [Ops.splitLosses, delta_eq R hn]
    change (scalar (ellP i A), scl (Four.sigma n * det A) (inv (scalar (ellP i A)))) =
      (scalar (n := n) (ellP i A), scalar (Four.sigma n * det A / ellP i A))
    rw [inv_scalar, scl_scalar, Rat.div_def]
  | atom j => by_cases h : i = j <;> simp only [Ops.splitLosses, Cone.splitLosses, h, ite_true,
      ite_false] <;> rfl

theorem split (hn : 2 ≤ n) {u : Four.Wire n} (hu : u.Valid) (i : Fin n) :
    (ops R).splitLeft i u.tag (plane u) = bit (Plane.split i u.tag).1 (u.splitLosses i).1 ∧
    (ops R).splitRight i u.tag (plane u) = bit (Plane.split i u.tag).2 (u.splitLosses i).2 := by
  rw [Ops.splitLeft, Ops.splitRight, plane, split_pair R hn, Cone.split_losses hn hu]
  exact ⟨rfl, rfl⟩

#print axioms bits
#print axioms packed
#print axioms split

end CCV.Spin.Mixed
