import CCV.MixedSeries.Fractions
import CCV.MixedSeries.Double

namespace CCV.MixedSeries
open Series

def scaled (m d : Nat) (x : Seq) : Seq := fun i => x i * power d (weight m i)

variable {m n i : Nat} {F : System Rat} {R : System Fraction} {x : Seq}

theorem rescale (h : Presents n R F) (ho : Ordered m n F) (hx : Solution n F x) :
    Solution n (liftInt (integer m n R)) (scaled m (common n R) x) := by
  let d := common n R
  let S := integer m n R
  let y := scaled m d x
  intro i hi
  have hu : (S.u i : Rat) = F.u i * power d (weight m i) := by
    have e := clear_exact (h.source i hi) (divides R hi).1 (fun _ => weight_pos m i)
    rw [show power (common n R) 0 = 1 from rfl, Rat.mul_one] at e
    exact e
  have ha : mv n (liftInt S).A y i = mv n F.A x i * power d (weight m i) := by
    rw [mv,mv,rs_right]
    apply rs_congr; intro j hj
    have e : (S.A i j : Rat) * power d (weight m j) = F.A i j * power d (weight m i) :=
      clear_exact (h.linear i hi j hj) (((divides R hi).2 j hj).1)
        (fun nz => weight_mono m (ho.linear i hi j hj nz))
    change (S.A i j : Rat) * (x j * power d (weight m j)) = _
    rw [Rat.mul_comm (x j), ← Rat.mul_assoc, e]
    grind
  have hq : bil n (liftInt S) y y i = bil n F x x i * power d (weight m i) := by
    rw [bil,bil,rs_right]
    apply rs_congr; intro j hj
    rw [rs_right]
    apply rs_congr; intro k hk
    have e : (S.Q i j k : Rat) * power d (weight m j + weight m k) =
        F.Q i j k * power d (weight m i) :=
      clear_exact (h.quad i hi j hj k hk) (((divides R hi).2 j hj).2 k hk)
        (fun nz => weight_quad ho.pos (ho.quad i hi j hj k hk nz))
    rw [power_add] at e
    change (S.Q i j k : Rat) * ((x j * power d (weight m j)) * (x k * power d (weight m k))) = _
    have e' := congrArg (· * (x j * x k)) e
    grind
  change x i * power d (weight m i) = (S.u i : Rat) + mv n (liftInt S).A y i + bil n (liftInt S) y y i
  rw [hu,ha,hq,hx i hi,Rat.add_mul,Rat.add_mul]

theorem iterate_scaled (h : Presents n R F) (ho : Ordered m n F) (hx : Solution n F x)
    (r : Nat) (hi : i < n) :
    (iterate m n (integer m n R) r i : Rat) =
      if level m i < 2^r then x i * power (common n R) (weight m i) else 0 :=
  iterate_eq (h.ordered ho) (rescale h ho hx) r hi

theorem integer_exact (h : Presents n R F) (ho : Ordered m n F) (hx : Solution n F x)
    (hi : i < n) : (solve m n (integer m n R) i : Rat) = x i * power (common n R) (weight m i) :=
  solve_eq (h.ordered ho) (rescale h ho hx) hi

def read (m n : Nat) (R : System Fraction) (i : Nat) : Rat :=
  (solve m n (integer m n R) i : Rat) / power (common n R) (weight m i)

theorem read_eq (h : Presents n R F) (ho : Ordered m n F) (hx : Solution n F x)
    (hi : i < n) : read m n R i = x i := by
  rw [read,integer_exact h ho hx hi,Rat.div_def,Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (power_pos h.positive _)),Rat.mul_one]

theorem recover (ho : Ordered m n F) (hx : Solution n F x) (hi : i < n) :
    read m n (present F) i = x i := read_eq (present_eq n F) ho hx hi

#print axioms rescale
#print axioms iterate_scaled
#print axioms integer_exact
#print axioms read_eq
#print axioms recover

end CCV.MixedSeries
