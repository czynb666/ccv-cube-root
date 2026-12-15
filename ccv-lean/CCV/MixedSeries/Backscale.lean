import CCV.MixedSeries.Rescale
import CCV.MixedSeries.Rounding

namespace CCV.MixedSeries
open Series

def base (m L d : Nat) := 8^L * d^(2*(L*m))

def multiplier (m L d g j t : Nat) :=
  g * 8^(L-(t+1)) * d^(2*(L*m) - weight m (t*m+j))

/-- Evaluate a lane of the positive-order vector and its old constant at 1/8.
    All multipliers are integers, including for the top retained order. -/
def restore (m L d g : Nat) (z : IVec) (j : Nat) (old : Int) : Fraction :=
  ⟨old * (base m L d : Int) + isum L (fun t => z (t*m+j) * (multiplier m L d g j t : Int)),
    g * base m L d⟩

def atEighth (m L : Nat) (x : Seq) (j : Nat) (a : Rat) : Rat :=
  a + rs L (fun t => (1/8 : Rat)^(t+1) * x (t*m+j))

def advance (m L d g : Nat) (z old : IVec) : IVec :=
  fun j => nearest g (restore m L d g z j (old j))

variable {m L d g j t : Nat} {a : Rat} {old : Int} {x : Seq} {z : IVec}

theorem flat_lt (hj : j < m) (ht : t < L) : t*m+j < L*m := by
  have h := Nat.mul_le_mul_right m ht
  rw [Nat.succ_mul] at h
  omega

theorem base_pos (m L : Nat) (hd : 0 < d) : 0 < base m L d :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hd)

theorem eighth_cancel (k : Nat) : (1/8 : Rat)^k * power 8 k = 1 := by
  induction k with
  | zero => rw [Rat.pow_zero,Rat.one_mul]; rfl
  | succ k ih =>
    rw [Rat.pow_succ, power_add 8 k 1]
    have he : (1/8 : Rat) * power 8 1 = 1 := by decide +kernel
    grind

theorem multiplier_eq (d g : Nat) (hj : j < m) (ht : t < L) :
    power d (weight m (t*m+j)) * (multiplier m L d g j t : Rat) =
      (1/8 : Rat)^(t+1) * ((g * base m L d : Nat) : Rat) := by
  let e := weight m (t*m+j)
  let v := 2*(L*m)
  have he : e ≤ v := by
    have := weight_bound m (t*m+j)
    have := flat_lt hj ht
    unfold e v
    omega
  have hd : power d e * power d (v-e) = power d v := by rw [← power_add,Nat.add_sub_of_le he]
  have hb : (1/8 : Rat)^(t+1) * power 8 L = power 8 (L-(t+1)) := by
    have h := power_add 8 (t+1) (L-(t+1))
    rw [Nat.add_sub_of_le (show t+1 ≤ L from ht)] at h
    rw [h,← Rat.mul_assoc,eighth_cancel,Rat.one_mul]
  rw [multiplier, base]
  simp only [Rat.natCast_mul]
  change power d e * (g * power 8 (L-(t+1)) * power d (v-e)) =
    (1/8 : Rat)^(t+1) * (g * (power 8 L * power d v))
  grind

theorem restore_exact (hd : 0 < d) (hj : j < m) (h0 : Represents ⟨old,g⟩ a)
    (hz : ∀ i, i < L*m → (z i : Rat) = x i * power d (weight m i)) :
    Represents (restore m L d g z j old) (atEighth m L x j a) := by
  refine ⟨Nat.mul_pos h0.1 (base_pos _ _ hd),?_⟩
  have hold : a * (g : Rat) = (old : Rat) := h0.2
  simp only [restore,atEighth,Rat.intCast_add,cast_sum,Rat.add_mul]
  have he : a * ((g * base m L d : Nat) : Rat) = ((old * (base m L d : Int) : Int) : Rat) := by
    rw [Rat.intCast_mul,Rat.intCast_natCast,Rat.natCast_mul,← Rat.mul_assoc,hold]
  rw [he,rs_right]
  apply congrArg (_ + ·)
  apply rs_congr; intro t ht
  simp only [asRat, Rat.intCast_mul, Rat.intCast_natCast, hz _ (flat_lt hj ht)]
  rw [Rat.mul_assoc (x _),multiplier_eq d g hj ht]
  grind

theorem advance_eq {F : System Rat} {R : System Fraction} {v : IVec} {y : Seq}
    (hp : Presents (L*m) R F) (ho : Ordered m (L*m) F) (hx : Solution (L*m) F x)
    (hj : j < m) (h0 : Represents ⟨v j,g⟩ (y j)) :
    advance m L (common (L*m) R) g (solve m (L*m) (integer m (L*m) R)) v j =
      Spin.Grid.code g (atEighth m L x j (y j)) :=
  nearest_code (restore_exact hp.positive hj h0 (fun _ hi => integer_exact hp ho hx hi)) g

#print axioms multiplier_eq
#print axioms restore_exact
#print axioms advance_eq

end CCV.MixedSeries
