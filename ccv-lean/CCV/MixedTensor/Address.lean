import CCV.MixedTensor.Core

namespace CCV.MixedTensor

open CCV.MixedSeries

variable {P k t i c j L : Nat}

/-- P padded rows in each order. The t-th block stores order t+1. -/
def start (P k t i : Nat) := t * (P*(k+1)) + i*(k+1)

def onFlat {α : Type} (P k : Nat) (f : Nat → Nat → Nat → α) (p : Nat) : α :=
  let m := P*(k+1)
  f (p / m) (p % m / (k+1)) (p % m % (k+1))

private theorem row_end (hi : i < P) (w : Nat) : i*w + w ≤ P*w := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hi

theorem start_before (hj : j < i) (P k t : Nat) :
    start P k t j + (k+1) ≤ start P k t i := by
  rw [start, start, Nat.add_assoc]
  exact Nat.add_le_add_left (row_end hj _) _

theorem start_end (hi : i < P) (ht : t < L) (k : Nat) :
    start P k t i + (k+1) ≤ L * (P*(k+1)) := by
  rw [start, Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left (row_end hi _) _) (row_end ht _)

theorem address_lt (hi : i < P) (ht : t < L) (hc : c < k+1) :
    start P k t i + c < L * (P*(k+1)) :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) (start_end hi ht k)

private theorem unpack {a w b : Nat} (h : b < w) :
    (a*w+b)/w = a ∧ (a*w+b)%w = b := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt h),
    Nat.div_eq_of_lt h, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  exact ⟨rfl, rfl⟩

theorem onFlat_at {α : Type} (f : Nat → Nat → Nat → α) (hi : i < P) (hc : c < k+1) :
    onFlat P k f (start P k t i + c) = f t i c := by
  have h := unpack (a := t) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) (row_end hi _))
  have g := unpack (a := i) hc
  simp only [onFlat, start, Nat.add_assoc, h.1, h.2, g.1, g.2]

theorem address_cases {p : Nat} (hP : 0 < P) (hp : p < L * (P*(k+1))) :
    ∃ t i c, t < L ∧ i < P ∧ c < k+1 ∧ p = start P k t i + c := by
  let m := P*(k+1)
  have hm : 0 < m := Nat.mul_pos hP (Nat.succ_pos k)
  refine ⟨p/m, p%m/(k+1), p%m%(k+1), (Nat.div_lt_iff_lt_mul hm).mpr hp,
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr (Nat.mod_lt p hm), Nat.mod_lt _ (Nat.succ_pos k), ?_⟩
  rw [start, Nat.add_assoc, Nat.mul_comm (p%m/(k+1)), Nat.div_add_mod,
    Nat.mul_comm (p/m), Nat.div_add_mod]

theorem address_level (hi : i < P) (hc : c < k+1) :
    level (P*(k+1)) (start P k t i + c) = t+1 := by
  rw [start, Nat.add_assoc]
  exact index_level (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) (row_end hi _)) t

theorem block_level (hi : i < P) (h : start P k t i ≤ j ∧ j < start P k t i + (k+1)) :
    level (P*(k+1)) j = t+1 := by
  have g := address_level (t := t) hi (by omega : j - start P k t i < k+1)
  rwa [Nat.add_sub_of_le h.1] at g

#print axioms onFlat_at
#print axioms address_cases
#print axioms block_level

end CCV.MixedTensor
