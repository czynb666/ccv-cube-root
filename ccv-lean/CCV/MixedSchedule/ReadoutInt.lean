import CCV.MixedSchedule.ReadoutTests
import CCV.Words.ProductsSigned

namespace CCV.MixedSchedule.Readout

open Spin

variable {n a P : Nat}

def total (f : Fin n → Int) : Int :=
  Words.intSum n (fun i => if h : i < n then f ⟨i,h⟩ else 0)

def free (v : Cell P (a+1)) (i : Fin (a+1)) : Int :=
  if h : i.val < a then (v (Fin.succ ⟨i.val,h⟩)).toInt else 0

def vector (v : Cell P (a+1)) : Fin (a+1) → Int :=
  let mass := total (free v)
  fun i => free v i - if i = Fin.last a then mass else 0

def weightedSquare (v : Cell P (a+1)) : Int :=
  let z := vector v
  ((a+1 : Nat) : Int) * total (fun i => z i * z i)

def shiftedDet (v : Cell P (a+1)) : Int :=
  let t := Series.radix (bits P (a+1)) + (v 0).toInt
  (a : Int)*t*t - weightedSquare v

/-- Small means at or below the cutoff, including equality. -/
structure Tests (n : Nat) (α : Type) where
  bit : α
  p : Fin n → α
  q : Fin n → α

/-- No inverses or divisions. The determinant scale is a times the grid squared. -/
def tests (v : Cell P (a+1)) : Tests (a+1) Bool :=
  let g := Series.radix (bits P (a+1))
  let x := (v 0).toInt
  let z := vector v
  let u := (a : Int)*(g+x)
  let t := 3 * shiftedDet v
  let b := g - 3*x
  ⟨decide (3*x ≤ g) && decide (9*weightedSquare v ≤ (a : Int)*b*b),
   fun i => decide (t ≤ 4*g*(u - ((a+1 : Nat) : Int)*z i)),
   fun i => decide (t ≤ 4*g*(u + ((a+1 : Nat) : Int)*z i))⟩

def scan (t : Tests n Bool) : List (Fin n) → Model.Plane n
  | [] => .top
  | i :: is => if t.q i then (if t.p i then .bot else .atom i) else scan t is

def select (t : Tests n Bool) : Model.Kind → Model.Val n
  | .bit => .bit (!t.bit)
  | .plane => .plane (scan t (List.finRange n))

private theorem cast_total (f : Fin n → Int) :
    (total f : Rat) = Four.sum (fun i => (f i : Rat)) := by
  let z := fun i => if h : i < n then f ⟨i,h⟩ else 0
  rw [Grid.sum_total _ (fun i => (z i : Rat)) (fun i => by simp only [z, dite_eq_left i.isLt])]
  suffices ∀ m, (Words.intSum m z : Rat) = Ball.total m (fun i => (z i : Rat)) from this n
  intro m
  induction m with
  | zero => exact Rat.intCast_zero
  | succ m ih => rw [Words.intSum, Rat.intCast_add, ih, Ball.total]

private theorem cast_sub (x y : Int) : ((x-y : Int) : Rat) = (x : Rat) - y := by
  rw [Int.sub_eq_add_neg, Rat.intCast_add, Rat.intCast_neg]; grind

abbrev matrix (v : Cell P (a+1)) := Coordinates.decode (loadCell v)
private def g (P n : Nat) := (2 : Rat)^bits P n

private theorem g_pos (P n : Nat) : 0 < g P n := Rat.pow_pos (by decide)

private theorem unscale (P n : Nat) (x : Int) :
    (x : Rat) = g P n * Series.decode (bits P n) x := by
  rw [Rat.mul_comm]
  exact (Rat.div_mul_cancel (Rat.ne_of_gt (g_pos P n))).symm

private theorem cast_scalar (v : Cell P (a+1)) :
    ((v 0).toInt : Rat) = g P (a+1) * (matrix v).a := unscale _ _ _

private theorem cast_vector (v : Cell P (a+1)) (i : Fin (a+1)) :
    (vector v i : Rat) = g P (a+1) * (matrix v).z i := by
  let z : Spin.Z (a+1) := fun j => if h : j.val < a then (loadCell v).2 ⟨j.val,h⟩ else 0
  have e (j : Fin (a+1)) : (free v j : Rat) = g P (a+1) * z j := by
    unfold free z
    split
    · exact unscale _ _ _
    · rw [Rat.intCast_zero, Rat.mul_zero]
  change ((free v i - (if i = Fin.last a then total (free v) else 0) : Int) : Rat) =
    g P (a+1) * (z i - Four.spike (Fin.last a) (Four.sum z) i)
  rw [cast_sub, e, Four.spike]
  split
  · simp only [cast_total, e, Four.sum_mul]; grind
  · rw [Rat.intCast_zero]; grind

private theorem d_weight (hn : 3 ≤ a+1) : ((a+1 : Nat) : Rat) = (a : Rat)*d (a+1) := by
  have ha := Rat.natCast_pos.mpr (by omega : 0 < a)
  rw [d_eq, show ((a+1 : Nat) : Rat) - 1 = (a : Rat) by
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide]; grind,
    Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt ha)]

private def factor (P a : Nat) := (a : Rat) * g P (a+1) * g P (a+1)

private theorem factor_pos (hn : 3 ≤ a+1) (P : Nat) : 0 < factor P a :=
  Rat.mul_pos (Rat.mul_pos (Rat.natCast_pos.mpr (by omega)) (g_pos ..)) (g_pos ..)

private theorem cast_square (hn : 3 ≤ a+1) (v : Cell P (a+1)) :
    (weightedSquare v : Rat) = factor P a * dot (matrix v).z (matrix v).z := by
  let z := (matrix v).z
  have e (i : Fin (a+1)) : ((vector v i * vector v i : Int) : Rat) =
      (g P (a+1)*g P (a+1)) * (z i * z i) := by
    rw [Rat.intCast_mul, cast_vector]; unfold z; grind
  rw [weightedSquare, Rat.intCast_mul, Rat.intCast_natCast, d_weight hn, cast_total]
  simp only [e, Four.sum_mul, factor, dot, z]
  grind

private theorem cast_grid (P n : Nat) : (Series.radix (bits P n) : Rat) = g P n :=
  Series.radix_cast _

private theorem cast_det (hn : 3 ≤ a+1) (v : Cell P (a+1)) :
    (shiftedDet v : Rat) = factor P a * det (Mixed.shiftI (matrix v)) := by
  simp only [shiftedDet, cast_sub, Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_add,
    cast_grid, cast_scalar, cast_square hn, factor, shift_det]
  grind

private theorem compare_scaled {s x y : Rat} {i j : Int} (hs : 0 < s)
    (hi : (i : Rat) = s*x) (hj : (j : Rat) = s*y) : i ≤ j ↔ x ≤ y := by
  rw [← Rat.intCast_le_intCast, hi, hj]
  exact ⟨fun e => Rat.le_of_mul_le_mul_left e hs,
    fun e => Rat.mul_le_mul_of_nonneg_left e (Rat.le_of_lt hs)⟩

private theorem three : ((3 : Int) : Rat) = 3 := by decide +kernel
private theorem four : ((4 : Int) : Rat) = 4 := by decide +kernel
private theorem nine : ((9 : Int) : Rat) = 9 := by decide +kernel

variable (hn : 3 ≤ a+1) (v : Cell P (a+1))
  (hp : (Congruence.tensorRep hn).PD (matrix v))

include hp

theorem bit_iff : (tests v).bit = true ↔
    (model hn).le ((model hn).bounded (matrix v)) (model hn).cutoff := by
  change _ ↔ (Congruence.tensorRep hn).LE (Mixed.bounded (matrix v)) (inv (scalar 4))
  rw [bit_test _ hp]
  simp only [tests, Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr
  · apply compare_scaled (g_pos P (a+1))
    · rw [Rat.intCast_mul, three, cast_scalar]; grind
    · rw [cast_grid, Rat.mul_one]
  · apply compare_scaled (factor_pos hn P)
    · rw [Rat.intCast_mul, nine, cast_square hn]; grind
    · simp only [Rat.intCast_mul, Rat.intCast_natCast, cast_sub, cast_grid, three, cast_scalar,
        factor]
      grind

theorem p_iff (i : Fin (a+1)) : (tests v).p i = true ↔
    (model hn).le ((model hn).ellP i ((model hn).bounded (matrix v))) (model hn).cutoff := by
  change _ ↔ (Congruence.tensorRep hn).LE (scalar (ellP i (Mixed.bounded (matrix v))))
    (inv (scalar 4))
  rw [p_test _ (by omega) hp (Coordinates.centered _) i]
  simp only [tests, decide_eq_true_eq]
  apply compare_scaled (factor_pos hn P)
  · rw [Rat.intCast_mul, three, cast_det hn]; grind
  · simp only [Rat.intCast_mul, Rat.intCast_natCast, cast_sub, Rat.intCast_add, cast_grid,
      cast_scalar, cast_vector, four, d_weight hn, factor]
    grind

theorem q_iff (i : Fin (a+1)) : (tests v).q i = true ↔
    (model hn).le ((model hn).ellQ i ((model hn).bounded (matrix v))) (model hn).cutoff := by
  change _ ↔ (Congruence.tensorRep hn).LE (scalar (ellQ i (Mixed.bounded (matrix v))))
    (inv (scalar 4))
  rw [q_test _ (by omega) hp (Coordinates.centered _) i]
  simp only [tests, decide_eq_true_eq]
  apply compare_scaled (factor_pos hn P)
  · rw [Rat.intCast_mul, three, cast_det hn]; grind
  · simp only [Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_add, cast_grid,
      cast_scalar, cast_vector, four, d_weight hn, factor]
    grind

theorem scan_eq (is : List (Fin (a+1))) : scan (tests v) is =
    Lift.Mixed.inspect (model hn) ((model hn).bounded (matrix v)) is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [scan, Lift.Mixed.inspect, q_iff hn v hp, p_iff hn v hp, ih]

#print axioms bit_iff
#print axioms p_iff
#print axioms q_iff

end CCV.MixedSchedule.Readout

namespace CCV.MixedSchedule

open Spin Readout

variable {a P : Nat}

def readout (k : Model.Kind) (v : Cell P (a+1)) : Model.Val (a+1) := select (tests v) k

theorem readout_eq (hn : 3 ≤ a+1) (k : Model.Kind) (v : Cell P (a+1))
    (hp : (Congruence.tensorRep hn).PD (Coordinates.decode (loadCell v))) :
    readout k v = Lift.Mixed.decode (model hn) k (Coordinates.decode (loadCell v)) := by
  cases k with
  | bit =>
    rw [readout, select, Lift.Mixed.decode, Model.Val.bit.injEq]
    rw [show (!((tests v).bit)) = (if (tests v).bit then false else true) by
      cases (tests v).bit <;> rfl]
    simp only [bit_iff hn v hp]
  | plane => exact congrArg Model.Val.plane (scan_eq hn v hp _)

theorem readout_eq_model (hn : 3 ≤ a+1) (k : Model.Kind) (v : Cell P (a+1))
    (hp : (model hn).PD (Coordinates.decode (loadCell v))) :
    readout k v = Lift.Mixed.decode (model hn) k (Coordinates.decode (loadCell v)) :=
  readout_eq hn k v ((Mixed.pd_iff (Congruence.tensorRep hn) (by omega)).mp hp)

#print axioms readout_eq
#print axioms readout_eq_model

end CCV.MixedSchedule
