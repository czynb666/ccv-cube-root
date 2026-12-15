import CCV.Spin.PlaneCoord

namespace CCV.Spin

variable {n : Nat}

/-- Inverse of left Jordan multiplication by `p`, not multiplication by `inv p`. -/
def linv (p X : Mat n) : Mat n :=
  let c := (p.a * X.a - dot p.z X.z) / det p
  ⟨c, fun i => (X.z i - c * p.z i) / p.a⟩

def increment (p H V : Mat n) : Mat n :=
  linv p (scl (-1) (add (jordan H (inv p)) (jordan H V)))

namespace Solve

theorem cancel {a x y : Rat} (ha : a ≠ 0) (h : x * a = y * a) : x = y := by
  have e := congrArg (fun t => t * a⁻¹) h
  simpa only [Rat.mul_assoc, Rat.mul_inv_cancel a ha, Rat.mul_one] using e

theorem dot_lin (x y z : Z n) (s t : Rat) :
    dot x (fun i => s * y i + t * z i) = s * dot x y + t * dot x z := by
  change dot x (Four.plus (Four.scale s y) (Four.scale t z)) = _
  rw [dot_plus_right, dot_scale_right, dot_scale_right]

theorem comm (X Y : Mat n) : jordan X Y = jordan Y X := by
  apply Mat.ext
  · simp only [jordan, dot_comm X.z Y.z]; grind
  · intro i; simp only [jordan]; grind

theorem right_add (X Y Z : Mat n) : jordan X (add Y Z) = add (jordan X Y) (jordan X Z) := by
  apply Mat.ext
  · simp only [add, jordan, dot_plus_right]; grind
  · intro i; simp only [jordan, add, Four.plus]; grind

theorem left_add (X Y Z : Mat n) : jordan (add X Y) Z = add (jordan X Z) (jordan Y Z) := by
  rw [comm, right_add, comm Z X, comm Z Y]

theorem right_scl (X Y : Mat n) (t : Rat) : jordan X (scl t Y) = scl t (jordan X Y) := by
  apply Mat.ext
  · simp only [scl, jordan, dot_scale_right]; grind
  · intro i; simp only [jordan, scl, Four.scale]; grind

theorem inverse_identity {p : Mat n} (hd : det p ≠ 0) : jordan p (inv p) = scalar 1 := by
  have h : jordan p (hat p) = scalar (det p) := by
    apply Mat.ext
    · simp only [jordan, hat, scalar, det, dot_neg_right]; grind
    · intro i; simp only [jordan, hat, scalar]; grind
  rw [inv, right_scl, h]
  apply Mat.ext
  · exact (Rat.mul_comm ..).trans (Rat.mul_inv_cancel _ hd)
  · intro i; exact Rat.mul_zero _

variable {p : Mat n}

theorem linv_left (ha : p.a ≠ 0) (hd : det p ≠ 0) (X : Mat n) :
    linv p (jordan p X) = X := by
  have e : (p.a * (jordan p X).a - dot p.z (jordan p X).z) / det p = X.a := by
    apply cancel hd
    rw [Rat.div_mul_cancel hd]
    simp only [jordan, dot_lin, det]
    grind
  apply Mat.ext
  · exact e
  · intro i
    simp only [linv, e]
    apply cancel ha
    rw [Rat.div_mul_cancel ha]; simp only [jordan]; grind

theorem linv_right (ha : p.a ≠ 0) (hd : det p ≠ 0) (X : Mat n) :
    jordan p (linv p X) = X := by
  have e : (linv p X).a * det p = p.a * X.a - dot p.z X.z := Rat.div_mul_cancel hd
  have h (i : Fin n) : p.a * (linv p X).z i + (linv p X).a * p.z i = X.z i := by
    rw [Rat.mul_comm, show (linv p X).z i * p.a = X.z i - (linv p X).a * p.z i from
      Rat.div_mul_cancel ha]
    grind
  have dv := dot_lin p.z (linv p X).z p.z p.a (linv p X).a
  rw [funext h] at dv
  apply Mat.ext _ h
  apply cancel ha
  unfold det at e
  simp only [jordan]
  grind

theorem linv_centered (hp : Centered p) {X : Mat n} (hx : Centered X) :
    Centered (linv p X) := by
  let c := (linv p X).a
  change Four.sum (fun i => (X.z i - c * p.z i) / p.a) = 0
  rw [show (fun i => (X.z i - c * p.z i) / p.a) =
      (fun i => p.a⁻¹ * (X.z i - c * p.z i)) from funext fun i => by
        rw [Rat.div_def, Rat.mul_comm],
    Four.sum_mul, Four.sum_sub, Four.sum_mul, hp, hx]
  grind

/-- The quadratic row uses the old parent's exact inverse, even when the
    saved output has a nonzero additive residual. -/
theorem quadratic_iff (ha : p.a ≠ 0) (hd : det p ≠ 0) (H V : Mat n) :
    jordan (add p H) (add (inv p) V) = scalar 1 ↔ V = increment p H V := by
  rw [left_add, right_add, inverse_identity hd, right_add]
  let T := add (jordan H (inv p)) (jordan H V)
  change add (add (scalar 1) (jordan p V)) T = scalar 1 ↔ V = linv p (scl (-1) T)
  constructor
  · intro h
    have e : jordan p V = scl (-1) T := by
      apply Mat.ext
      · have ea := congrArg Mat.a h
        simp only [add, scalar, scl] at ea ⊢; grind
      · intro i
        have ez := congrArg (fun A => A.z i) h
        simp only [add, scalar, scl, Four.plus, Four.scale] at ez ⊢; grind
    rw [← e, linv_left ha hd]
  · intro h
    rw [h, linv_right ha hd]
    apply Mat.ext
    · simp only [add, scalar, scl]; grind
    · intro i; simp only [add, scalar, scl, Four.plus, Four.scale]; grind

theorem frozen_increment (ha : p.a ≠ 0) (hd : det p ≠ 0) (H y : Mat n)
    (hnew : det (add p H) ≠ 0) :
    let V := sub (add (inv (add p H)) (sub y (inv p))) y
    V = sub (inv (add p H)) (inv p) ∧ V = increment p H V := by
  intro V
  have h : V = sub (inv (add p H)) (inv p) := by
    apply Mat.ext
    · simp only [V, sub, add]; grind
    · intro i; simp only [V, sub, add, Four.plus]; grind
  refine ⟨h, (quadratic_iff ha hd H V).mp ?_⟩
  have e : add (inv p) V = inv (add p H) := by
    rw [h]
    apply Mat.ext
    · simp only [sub, add]; grind
    · intro i; simp only [sub, add, Four.plus]; grind
  rw [e, inverse_identity hnew]

#print axioms linv_left
#print axioms linv_right
#print axioms linv_centered
#print axioms quadratic_iff
#print axioms frozen_increment

end Solve
end CCV.Spin
