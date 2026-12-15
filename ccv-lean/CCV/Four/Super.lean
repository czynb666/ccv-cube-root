import CCV.Four.Cone
import CCV.Four.SuperRatio

namespace CCV.Four

variable {n : Nat} {w v : Fin n → Rat}

theorem Full.div_superadd (hw : Full w) (hv : Full v) (i : Fin n) :
    delta w / r w i + delta v / r v i ≤ delta (plus w v) / r (plus w v) i :=
  div_superadd_of_pos (hw.r_pos i) (hv.r_pos i)

/-- Both inputs are compared at the same index maximizing the output
compression. The individual maximizing indices need not coincide. -/
theorem Full.b_superadd (hw : Full w) (hv : Full v) :
    b w + b v ≤ b (plus w v) := by
  obtain ⟨j, _⟩ := hw.exists_max
  have hp : 0 < a (plus w v) := by
    have hj := r_le_a (plus w v) j
    rw [r_plus] at hj
    have := hw.r_pos j
    have := hv.r_pos j
    grind
  obtain ⟨i, hi⟩ : ∃ i, r (plus w v) i = a (plus w v) := peak_mem hp
  calc
    b w + b v ≤ delta w / r w i + delta v / r v i :=
      Rat.le_trans (Rat.add_le_add_right.mpr (hw.b_le_div i))
        (Rat.add_le_add_left.mpr (hv.b_le_div i))
    _ ≤ delta (plus w v) / r (plus w v) i := hw.div_superadd hv i
    _ = b (plus w v) := by rw [hi, b]

#print axioms Full.div_superadd
#print axioms Full.b_superadd

end CCV.Four
