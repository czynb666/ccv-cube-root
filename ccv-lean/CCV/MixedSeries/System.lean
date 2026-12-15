import CCV.Series.IntegerMatrix
import CCV.Series.Doubling

namespace CCV.MixedSeries
open Series

/-- There are m scalar coordinates in each positive order. The index of
    order k+1, coordinate i is k*m+i. Zero order is not an unknown. -/
structure System (α : Type) where
  u : Nat → α
  A : Nat → Nat → α
  Q : Nat → Nat → Nat → α

def level (m p : Nat) := p / m + 1
def weight (m p : Nat) := p + 1 + m * (p / m)

structure Ordered {α : Type} [OfNat α 0] (m n : Nat) (F : System α) : Prop where
  pos : 0 < m
  linear : ∀ i, i < n → ∀ j, j < n → F.A i j ≠ 0 → j < i
  quad : ∀ i, i < n → ∀ j, j < n → ∀ k, k < n → F.Q i j k ≠ 0 →
    level m j + level m k = level m i

def bil (n : Nat) (F : System Rat) (x y : Seq) (i : Nat) : Rat :=
  rs n fun j => rs n fun k => F.Q i j k * (x j * y k)

def Solution (n : Nat) (F : System Rat) (x : Seq) : Prop :=
  ∀ i, i < n → x i = F.u i + mv n F.A x i + bil n F x x i

def liftInt (F : System Int) : System Rat where
  u i := F.u i
  A i j := F.A i j
  Q i j k := F.Q i j k

variable {m n p j k : Nat}

theorem index_level (hp : p < m) (t : Nat) : level m (t*m+p) = t+1 := by
  rw [level, Nat.add_comm (t*m), Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt hp, Nat.zero_add]

theorem level_mono (h : j ≤ k) : level m j ≤ level m k :=
  Nat.succ_le_succ (Nat.div_le_div_right h)

theorem level_lt (h : level m j < level m k) : j < k :=
  Nat.lt_of_not_le fun e => Nat.not_lt_of_le (level_mono e) h

theorem level_bound (hm : 0 < m) (h : p < L*m) : level m p ≤ L :=
  (Nat.div_lt_iff_lt_mul hm).mpr h

theorem weight_pos (m p : Nat) : 0 < weight m p := by unfold weight; omega

theorem weight_mono (m : Nat) (h : j < k) : weight m j < weight m k := by
  have hd : j / m ≤ k / m := Nat.div_le_div_right (Nat.le_of_lt h)
  have := Nat.mul_le_mul_left m hd
  unfold weight
  omega

theorem weight_bound (m p : Nat) : weight m p ≤ 2*p+1 := by
  have := Nat.mod_add_div p m
  unfold weight
  omega

/-- The extra block offset pays for the denominator of a quadratic
    coefficient even when both parent coordinates are last in their blocks. -/
theorem weight_quad (hm : 0 < m) (h : level m j + level m k = level m p) :
    weight m j + weight m k < weight m p := by
  have hr : p/m = j/m + k/m + 1 := by unfold level at h; omega
  have hh := congrArg (m * ·) hr
  simp only [Nat.mul_add, Nat.mul_one] at hh
  have := Nat.mod_add_div j m
  have := Nat.mod_add_div k m
  have := Nat.mod_add_div p m
  have := Nat.mod_lt j hm
  have := Nat.mod_lt k hm
  unfold weight
  omega

theorem Ordered.cast {F : System Int} (h : Ordered m n F) : Ordered m n (liftInt F) := by
  refine ⟨h.pos, ?_, ?_⟩
  · intro i hi a ha e
    exact h.linear i hi a ha (fun z => e (by simp [liftInt,z]))
  · intro i hi a ha c hc e
    exact h.quad i hi a ha c hc (fun z => e (by simp [liftInt,z]))

#print axioms weight_quad
#print axioms Ordered.cast

end CCV.MixedSeries
