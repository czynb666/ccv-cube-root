import CCV.Slots.Core

namespace CCV.Slots

open CCV.Ball CCV.Spin

private theorem total_congr {m : Nat} {f g : Nat → Rat} (h : ∀ i, i < m → f i = g i) :
    total m f = total m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [total, total, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem total_mul (r : Rat) (m : Nat) (f : Nat → Rat) :
    r * total m f = total m (fun i => r * f i) := by
  induction m with
  | zero => exact Rat.mul_zero _
  | succ m ih => rw [total, Rat.mul_add, ih, total]

private theorem total_add (m : Nat) (f g : Nat → Rat) :
    total m (fun i => f i + g i) = total m f + total m g := by
  induction m with
  | zero => simp only [total, Rat.zero_add]
  | succ m ih => simp only [total, ih]; grind

private theorem total_head (m : Nat) (f : Nat → Rat) :
    total (m+1) f = f 0 + total m (fun j => f (j+1)) := by
  induction m with
  | zero => simp only [total, Rat.zero_add, Rat.add_zero]
  | succ m ih => rw [total, ih, Rat.add_assoc]; rfl

/-- Reindex the triangle `j ≤ i ≤ k` by the input slot `j` and the gap `a = i-j`. -/
theorem total_triangle (k : Nat) (f : Nat → Nat → Rat) :
    total (k+1) (fun i => total (i+1) (f i)) =
      total (k+1) (fun j => total (k-j+1) (fun a => f (j+a) j)) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    -- Remove column zero, then shift both indices of the remaining triangle.
    have peel (i : Nat) := total_head i (f i)
    rw [funext peel, total_add, total_head (k+1) (fun i => total i (fun j => f i (j+1))),
      ih (fun i j => f (i+1) (j+1)),
      total_head (k+1) (fun j => total (k+1-j+1) (fun a => f (j+a) j))]
    simp only [Nat.sub_zero, Nat.zero_add, Nat.succ_sub_succ_eq_sub, Nat.succ_add,
      total, Rat.zero_add]

variable {n L : Nat} {V : Type} [Space V] (R : Rep n V) (C F : Nat → Mat n) (s z : Mat n)

/-- The ordered product coefficient acts on vectors, with no closure assumption on `Mat`. -/
def mulOp (k : Nat) (u : V) : V :=
  Box.vsum (fun a => R.op (C (k-a)) (R.op (F a) u)) (k+1)

theorem ip_mulOp (k : Nat) (t u : V) : ip t (mulOp R C F k u) = mulTest R C F k t u :=
  Box.ip_vsum ..

theorem ip_read_lift_mul {k : Nat} (hk : k ≤ L) (t : V) (u : Box L V) :
    ip t (Box.read k (Box.lift R C s (Box.lift R F z u))) =
      total (k+1) (fun j => (1/2 : Rat)^(k-j) * mulTest R C F (k-j) t (Box.read j u)) := by
  let f (i j : Nat) := (1/2 : Rat)^(k-i) * ((1/2 : Rat)^(i-j) *
    ip t (R.op (C (k-i)) (R.op (F (i-j)) (Box.read j u))))
  rw [Box.read_lift R C s hk, Box.conv, Box.ip_vsum]
  refine Eq.trans ?_ ((total_triangle k f).trans ?_)
  · apply total_congr; intro i hi
    have hiL := Nat.le_trans (Nat.le_of_lt_succ hi) hk
    rw [Box.term, ip_smul_right, R.op_sa, Box.read_lift R F z hiL, Box.conv,
      Box.ip_vsum, total_mul]
    apply total_congr; intro j _
    rw [Box.term, ip_smul_right, ← R.op_sa]
  · apply total_congr; intro j _
    rw [mulTest, total_mul]
    apply total_congr; intro a ha
    dsimp only [f]
    rw [Nat.add_sub_cancel_left, ← Nat.sub_sub, ← Rat.mul_assoc,
      ← Lean.Grind.Semiring.pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ ha)]

theorem project_lift_mul (u : Box L V) :
    Box.project (Box.lift R C s (Box.lift R F z u)) = R.op s (R.op z (Box.project u)) := by
  rw [Box.project_lift, Box.project_lift]

/-- The truncated ordered product fixes the ordinary slots. The independent endpoint
    composition fixes the projection, which together with those slots determines the box. -/
theorem lift_mul (u : Box L V) :
    Box.lift R C s (Box.lift R F z u) =
      Box.complete L (fun k => Box.vsum (fun j =>
        smulV ((1/2 : Rat)^(k-j)) (mulOp R C F (k-j) (Box.read j u))) (k+1))
        (R.op s (R.op z (Box.project u))) := by
  apply Box.ext_project R
  · intro k hk
    apply R.ext; intro t
    rw [ip_read_lift_mul R C F s z hk, Box.read_complete hk, Box.ip_vsum]
    simp only [ip_smul_right, ip_mulOp]
  · rw [project_lift_mul, Box.project_complete R]

theorem lift_mul_id
    (h : ∀ k, k ≤ L → ∀ t u, mulTest R C F k t u = if k = 0 then ip t u else 0)
    (hs : ∀ u, R.op s (R.op z u) = u) (u : Box L V) :
    Box.lift R C s (Box.lift R F z u) = u := by
  apply Box.ext_project R
  · intro k hk
    apply R.ext; intro t
    rw [ip_read_lift_mul R C F s z hk, Box.total_point _ k _ (by
      intro j hj hne
      rw [h (k-j) (by omega), ite_eq_right (by omega), Rat.mul_zero]),
      ite_eq_left (Nat.lt_succ_self k), Nat.sub_self, Rat.pow_zero, Rat.one_mul,
      h 0 (Nat.zero_le _), ite_eq_left rfl]
  · rw [project_lift_mul, hs]

#print axioms total_triangle
#print axioms ip_mulOp
#print axioms ip_read_lift_mul
#print axioms project_lift_mul
#print axioms lift_mul
#print axioms lift_mul_id

end CCV.Slots
