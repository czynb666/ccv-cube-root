import CCV.Defect.Circuit
import CCV.Defect.ErrorCore

namespace CCV.Defect

variable {u x y : Rat} {G : Net} {m j h : Nat}

theorem E.of_ratio (h : E u (x / y) 1) (hy : 0 < y) : E u x y := by
  have hh := h.mul_right hy
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hy), Rat.one_mul] at hh

private theorem succ_budget (n : Nat) (u : Rat) :
    ((n+1 : Nat) : Rat) * u = (n : Rat)*u + u := by
  rw [Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 by decide +kernel, Rat.one_mul]

/-- The temporal induction follows one fixed row. It never feeds an error on
the true value of a parent back into the following stage. -/
theorem temporal {d : Nat → Rat} (start : d 0 = 1)
    (pos : ∀ i, i ≤ h → 0 < d i)
    (step : ∀ i, i < h → E u (d (i+1) / d i) 1) : E ((h : Rat)*u) (d h) 1 := by
  induction h with
  | zero =>
    rw [start, show ((0 : Nat) : Rat) = 0 by decide +kernel, Rat.zero_mul]
    exact E.refl _
  | succ n ih =>
    have hn := pos n (Nat.le_succ _)
    have hn1 := pos (n+1) (Nat.le_refl _)
    have prev := ih (fun i hi => pos i (Nat.le.step hi)) (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have next := (step n (Nat.lt_succ_self n)).of_ratio hn
    rw [succ_budget, Rat.add_comm]
    exact next.trans prev hn1 hn (by decide)

theorem Gate.Valid.stable {g : Gate} {v : Nat} {X Y : Values} (hg : g.Valid v)
    (px : Positive X v) (py : Positive Y v) (hu : 0 ≤ u)
    (parents : ∀ a, a < v → E u (X a) (Y a)) : E u (g.value j X) (g.value j Y) := by
  cases g with
  | src b =>
    have hp := Rat.pow_pos (n := j) (factor_pos b)
    exact (E.refl _).mono hp hp hu
  | recip a => exact (parents a hg).one_div (px a hg) (py a hg)
  | avg a b p => exact (parents a hg.1).mix (parents b hg.2.1) hg.2.2.1 hg.2.2.2

/-- One topological induction at the final scale. The budget is additive in
the row bound even with shared or coinciding parents. -/
theorem dag_once {Y : Values} (hg : Ordered G m) (py : Positive Y m) (hu : 0 ≤ u)
    (defects : ∀ v, v < m → E u (localRatio G j Y v) 1) :
    ∀ v, v < m → E ((m : Rat)*u) (exactAt G j m v) (Y v) := by
  have px := exact_pos hg j
  suffices aux : ∀ n, n ≤ m → ∀ v, v < n → E ((n : Rat)*u) (exactAt G j m v) (Y v) from
    aux m (Nat.le_refl m)
  intro n
  induction n with
  | zero => intro _ v hv; omega
  | succ n ih =>
    intro hn v hv
    have hm := Nat.lt_of_lt_of_le hv hn
    have hy := py.restrict (Nat.le_of_lt hm)
    have gate_pos := (hg v hm).value_pos hy j
    have gate_err := (hg v hm).stable (j := j) (px.restrict (Nat.le_of_lt hm)) hy
      (Rat.mul_nonneg Rat.natCast_nonneg hu)
      (fun a ha => ih (by omega) a (by omega))
    have hd : E u (Y v / (G v).value j Y) 1 := defects v hm
    have last := (hd.of_ratio gate_pos).symm
    rw [succ_budget, exact_step hg j hm]
    exact gate_err.trans last ((hg v hm).value_pos (px.restrict (Nat.le_of_lt hm)) j)
      gate_pos (py v hm)

#print axioms temporal
#print axioms dag_once

end CCV.Defect
