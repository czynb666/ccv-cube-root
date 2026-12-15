import Init

namespace CCV.Lift.Scalar

/-- Laws of arithmetic on strictly positive quantities. In particular, both
values and losses are positive by their type; no zero inverse occurs. -/
class Positive (F : Type) extends Add F, Mul F, LE F where
  one : F
  inv : F → F
  mul_assoc (x y z : F) : (x * y) * z = x * (y * z)
  mul_comm (x y : F) : x * y = y * x
  mul_one (x : F) : x * one = x
  mul_inv (x : F) : x * inv x = one
  mul_add (x y z : F) : x * (y + z) = x * y + x * z
  add_comm (x y : F) : x + y = y + x
  le_refl (x : F) : x ≤ x
  le_trans {x y z : F} : x ≤ y → y ≤ z → x ≤ z
  le_add_left (x y : F) : x ≤ x + y
  add_mono {x y z w : F} : x ≤ y → z ≤ w → x + z ≤ y + w
  mul_mono (x : F) {y z : F} : y ≤ z → x * y ≤ x * z

open Positive
variable {F : Type} [Positive F]

theorem le_add_right (x y : F) : y ≤ x + y := by
  rw [add_comm]; exact le_add_left y x

theorem one_mul (x : F) : one * x = x := by rw [mul_comm, mul_one]

theorem mul_inv_cancel (x y : F) : x * (inv x * y) = y := by
  rw [← mul_assoc, mul_inv, one_mul]

theorem inv_mul_cancel (x y : F) : inv x * (x * y) = y := by
  rw [← mul_assoc, mul_comm (inv x), mul_inv, one_mul]

private theorem inv_eq_of_mul_eq_one {x y : F} (h : x * y = one) : inv x = y := by
  calc
    inv x = inv x * one := (mul_one _).symm
    _ = inv x * (x * y) := congrArg (fun z => inv x * z) h.symm
    _ = y := inv_mul_cancel _ _

theorem inv_one : inv (one : F) = one := inv_eq_of_mul_eq_one (mul_one _)

theorem inv_inv (x : F) : inv (inv x) = x :=
  inv_eq_of_mul_eq_one ((mul_comm _ _).trans (mul_inv x))

theorem inv_mul (x y : F) : inv (x * y) = inv x * inv y := by
  apply inv_eq_of_mul_eq_one
  rw [mul_assoc, mul_comm (inv x), mul_inv_cancel, mul_inv]

theorem inv_anti {x y : F} (h : x ≤ y) : inv y ≤ inv x := by
  have k := mul_mono (inv x) h
  rw [mul_comm (inv x) x, mul_inv, mul_comm (inv x) y] at k
  have t := mul_mono (inv y) k
  rw [mul_one, inv_mul_cancel] at t
  exact t

def two : F := one + one
def half : F := inv (two : F)
def mean (x y : F) : F := half * (x + y)
def parallel (x y : F) : F := inv (inv x + inv y)

theorem one_le_two : (one : F) ≤ two := le_add_left _ _

theorem half_le_one : (half : F) ≤ one := by
  have h := inv_anti (one_le_two (F := F))
  rw [inv_one] at h
  exact h

theorem mean_self (x : F) : mean x x = x := by
  have h : two * x = x + x := by rw [mul_comm, two, mul_add, mul_one]
  rw [mean, ← h, half, inv_mul_cancel]

theorem parallel_le_left (x y : F) : parallel x y ≤ x := by
  have h := inv_anti (le_add_left (inv x) (inv y))
  rw [inv_inv] at h
  exact h

theorem parallel_le_right (x y : F) : parallel x y ≤ y := by
  have h := inv_anti (le_add_right (inv x) (inv y))
  rw [inv_inv] at h
  exact h

theorem parallel_mono {x y a b : F} (hx : x ≤ a) (hy : y ≤ b) :
    parallel x y ≤ parallel a b := inv_anti (add_mono (inv_anti hx) (inv_anti hy))

theorem parallel_scale (R x y : F) : R * parallel x y = parallel (R * x) (R * y) := by
  unfold parallel
  rw [inv_mul, inv_mul, ← mul_add, inv_mul, inv_inv]

theorem parallel_product (x y : F) : (x + y) * parallel x y = x * y := by
  have h : x * y * (inv x + inv y) = x + y := by
    rw [mul_add, mul_assoc x y (inv y), mul_inv, mul_one, mul_comm x y,
      mul_assoc, mul_inv, mul_one, add_comm]
  rw [← h, parallel, mul_assoc, mul_inv, mul_one]

theorem parallel_eq (x y : F) : parallel x y = x * y * inv (x + y) := by
  rw [← parallel_product x y, mul_comm _ (inv (x + y)), inv_mul_cancel]

def source (R : F) : Bool → F
  | true => R
  | false => inv R

def bump (R z : F) : F := z + half * inv R
def meet (R X Y : F) : F := bump R (parallel X Y)
def join (R X Y : F) : F := inv (bump R (inv (X + Y)))

theorem meet_eq (R X Y : F) : meet R X Y = X * Y * inv (X + Y) + inv (two * R) := by
  rw [meet, bump, parallel_eq, inv_mul, half]

theorem join_eq (R X Y : F) : join R X Y = inv (inv (X + Y) + inv (two * R)) := by
  rw [join, bump, inv_mul, half]

theorem scale_bump (R z : F) : R * bump R z = R * z + half := by
  rw [bump, mul_add, mul_comm half, mul_inv_cancel]

theorem mean_inv_mean (R X Y : F) : mean (inv (mean X Y)) (inv R) = bump R (inv (X + Y)) := by
  unfold mean bump
  rw [mul_add, inv_mul, mul_inv_cancel]

theorem meet_mean (R X Y : F) : mean (inv (mean (inv X) (inv Y))) (inv R) = meet R X Y :=
  mean_inv_mean R (inv X) (inv Y)

theorem join_mean (R X Y : F) : inv (mean (inv (mean X Y)) (inv R)) = join R X Y :=
  congrArg inv (mean_inv_mean R X Y)

#print axioms parallel_product
#print axioms meet_eq
#print axioms join_eq
#print axioms meet_mean
#print axioms join_mean

end CCV.Lift.Scalar
