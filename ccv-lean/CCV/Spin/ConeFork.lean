import CCV.Spin.ConeSlots
import CCV.Spin.Pseudo

namespace CCV.Spin.Cone

open CCV.Four

variable {n : Nat} {u v : Dir n}

def parallel (A B : Mat n) : Mat n := pinv (add (pinv A) (pinv B))

private theorem flip_add (A B : Mat n) : hat (add A B) = add (hat A) (hat B) := by
  refine Mat.ext rfl ?_; intro i; simp only [hat, add, plus]; grind

private theorem flip_compress (S A : Mat n) :
    hat (compress S A) = compress (hat S) (hat A) := by
  rw [compress_eq, compress_eq, det_hat]
  apply Mat.ext
  · simp only [hat, sub, scl, dot_neg_left, dot_neg_right]; grind
  · intro i; simp only [hat, sub, scl, scale, dot_neg_left, dot_neg_right]; grind

private theorem flip_pinv (A : Mat n) : hat (pinv A) = pinv (hat A) := by
  rw [pinv, pinv, det_hat]
  split
  · refine Mat.ext rfl ?_; intro i; simp only [hat, scl, scale]; grind
  · rw [inv, inv, det_hat]
    refine Mat.ext rfl ?_; intro i; simp only [hat, scl, scale]; grind

private theorem flip_parallel (A B : Mat n) :
    hat (parallel A B) = parallel (hat A) (hat B) := by
  rw [parallel, flip_pinv, flip_add, flip_pinv, flip_pinv, parallel]

theorem fork_meet (hn : 2 ≤ n) (u v : Dir n) :
    value (u.fork v).1 = compress (proj (u.fork v).1.tag) (add (value u) (value v)) := by
  cases u <;> cases v <;>
    simp only [Dir.fork, Dir.tag, value, proj, compress_zero, compress_one, compress_P hn,
      ellP_add, ellP_scl, ellP_P hn, ellP_C hn, Rat.mul_one, C_plus]
  · rename_i i x j y
    by_cases h : i = j
    · subst j
      simp only [ite_true, compress_P hn, ellP_add, ellP_scl, ellP_P hn, Rat.mul_one]
    · simp only [ite_eq_right h, compress_zero]
  · rw [Rat.add_comm]

theorem fork_meet_dual (hn : 2 ≤ n) (u v : Dir n) :
    dualValue (u.fork v).1 =
      compress (hat (proj (u.fork v).1.tag)) (add (dualValue u) (dualValue v)) := by
  rw [← hat_value, fork_meet hn, flip_compress, flip_add, hat_value, hat_value]

private theorem atom_inv_sum {x y : Rat} (hx : 0 < x) (hy : 0 < y) :
    (x * y / (x + y))⁻¹ = x⁻¹ + y⁻¹ := by
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt hx)
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt hy)
  grind

private theorem pinv_C (hn : 2 ≤ n) {w : Z n} (hw : Full w) : pinv (C w) = inv (C w) :=
  pinv_inv (Rat.ne_of_gt (det_C_pos hn hw))

private theorem pinv_P (hn : 2 ≤ n) (i : Fin n) (x : Rat) :
    pinv (scl x (P i)) = scl x⁻¹ (P i) := pinv_atom _ (det_P hn i) rfl _

private theorem swap_add (A B : Mat n) : add A B = add B A :=
  Mat.ext (Rat.add_comm ..) (fun _ => Rat.add_comm ..)

private theorem add_empty (A : Mat n) : add (scalar 0) A = A :=
  Mat.ext (Rat.zero_add _) (fun _ => Rat.zero_add _)

/-- Work on the inverse side of the span. Even when the span is singular,
    this equality can be inverted by the unconditional involution of `pinv`. -/
theorem fork_pinv (hn : 3 ≤ n) (hu : u.Valid) (hv : v.Valid) :
    pinv (value (u.fork v).2) = add (pinv (value u)) (pinv (value v)) := by
  have hn' : 2 ≤ n := by omega
  cases u with
  | empty => rw [Dir.fork, value, pinv_zero, add_empty]
  | atom i x =>
    change 0 < x at hu
    cases v with
    | empty => simp only [Dir.fork, value, pinv_zero]; rw [swap_add, add_empty]
    | atom j y =>
      change 0 < y at hv
      rw [Dir.fork]
      split <;> rename_i h
      · subst j
        simp only [value, pinv_P hn', atom_inv_sum hu hv]
        exact Mat.ext (Rat.add_mul ..) (fun _ => Rat.add_mul ..)
      · simp only [value, pinv_P hn', pinv_C hn' (packed_slots_swap hn h hu hv).1,
          inv_C_packed hn' h hu hv]
    | full w =>
      change Full w at hv
      simp only [Dir.fork, value, pinv_C hn' (hv.atomK i hu), pinv_C hn' hv, pinv_P hn',
        inv_C_atomK hn' hv i hu]
      exact swap_add ..
  | full w =>
    change Full w at hu
    cases v with
    | empty => simp only [Dir.fork, value, pinv_zero]; rw [swap_add, add_empty]
    | atom i x =>
      change 0 < x at hv
      simp only [Dir.fork, value, pinv_C hn' (hu.atomK i hv), pinv_C hn' hu, pinv_P hn',
        inv_C_atomK hn' hu i hv]
    | full z =>
      change Full z at hv
      simp only [Dir.fork, value, pinv_C hn' (hu.twoK hv), pinv_C hn' hu, pinv_C hn' hv,
        inv_C_twoK hn' hu hv]

theorem fork_span (hn : 3 ≤ n) (hu : u.Valid) (hv : v.Valid) :
    value (u.fork v).2 = parallel (value u) (value v) := by
  rw [parallel, ← fork_pinv hn hu hv, pinv_pinv (by omega)]

theorem fork_span_dual (hn : 3 ≤ n) (hu : u.Valid) (hv : v.Valid) :
    dualValue (u.fork v).2 = parallel (dualValue u) (dualValue v) := by
  rw [← hat_value, fork_span hn hu hv, flip_parallel, hat_value, hat_value]

#print axioms fork_meet
#print axioms fork_meet_dual
#print axioms fork_pinv
#print axioms fork_span
#print axioms fork_span_dual

end CCV.Spin.Cone
