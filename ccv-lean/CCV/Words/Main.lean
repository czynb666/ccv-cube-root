import CCV.Words.Bounds
import CCV.Words.ScheduleTrees
import CCV.Words.Size

namespace CCV.Words

open Bits Schedule

/-- Consecutive primary inputs, low bit first. -/
def pins (off : Nat) : Word := fun i => .var (off+i)

theorem pins_ready (W off : Nat) : Ready W (pins off) [] := fun _ _ => True.intro

theorem pins_depth (W off : Nat) : Shallow W (pins off) 0 := fun _ _ => Nat.le_refl _

/-- A single input-independent schedule works for all assignments. The size counts
    internal gates, in addition to the `2*W` input pins and the two constants. -/
theorem divide_family {W : Nat} (hw : 0 < W) :
    let out := divide W (pins 0) (pins W)
    (∃ s, Ext [] s ∧ s.length ≤ divPoly W ∧ Ready W out s) ∧
    Shallow W out (1641 * rounds W ^ 3) ∧ 2 * divBits W ≤ 10 * (W*W) ∧
    ∀ ρ, 0 < val ρ W (pins W) → val ρ W out = val ρ W (pins 0) / val ρ W (pins W) := by
  obtain ⟨s, hs, hn, he⟩ := (makeDivide (pins_ready W 0) (pins_ready W W)).mono (divideSize_le hw)
  refine ⟨⟨s, hs, by simpa using hn, he⟩, ?_, product_width hw, fun ρ => divide_val ρ _⟩
  simpa using divide_cubic (pins_depth W 0) (pins_depth W W)

/-- Magnitude, divisor and grid denominator each occupy `W` bits, followed by one sign pin.
    The error is cross-multiplied: with `b,g > 0`, one unit corresponds to `1/(b*g)`. -/
theorem grid_family {W : Nat} (hw : 0 < W) :
    let a : Signed := ⟨.var (3*W), pins 0⟩
    let out := grid W a (pins W) (pins (2*W))
    (∃ s, Ext [] s ∧ s.length ≤ gridPoly W ∧ Live (2*W) out s) ∧
    Signed.Bounded (2*W) out (1648 * rounds (2*W) ^ 3) ∧
    2 * divBits (2*W) ≤ 40 * (W*W) ∧
    ∀ ρ, 0 < val ρ W (pins W) →
      let e := gridError (a.value ρ W) (val ρ W (pins W)) (val ρ W (pins (2*W)))
      let v := out.value ρ (2*W)
      2 * e v ≤ val ρ W (pins W) ∧ ∀ k, e v ≤ e k ∧ (e v = e k → k.natAbs ≤ v.natAbs) := by
  let a : Signed := ⟨.var (3*W), pins 0⟩
  have ha : Live W a [] := ⟨True.intro, pins_ready W 0⟩
  have hd : Signed.Bounded W a 0 := ⟨Nat.le_refl _, pins_depth W 0⟩
  obtain ⟨s, hs, hn, he⟩ := grid_polynomial hw ha (pins_ready W W) (pins_ready W (2*W))
  refine ⟨⟨s, hs, by simpa using hn, he⟩, ?_, (grid_width hw).2, fun ρ hb => ?_⟩
  · simpa using grid_cubic hd (pins_depth W W) (pins_depth W (2*W))
  · exact ⟨grid_half ρ a _ hb, grid_optimal ρ a _ hb⟩

-- The deficit can change the floor, even on an exact multiple.
example : geomApprox 15 3 2 8 = 4 ∧ geomDiv 15 3 2 8 = 5 := by decide

example (ρ : Nat → Bool) :
    val ρ 4 (divide 4 (fun _ => .lit true) (fun i => .lit (decide (i < 2)))) = 5 := by
  rw [divide_val ρ _ (by simp [val, Expr.eval])]
  simp [val, Expr.eval]

-- Negative midpoint and most negative input in two's complement.
example (ρ : Nat → Bool) :
    sval ρ 9 (gridTwos 4 (fun i => .lit (decide (i = 3 ∨ i = 0)))
      (Wire.unitAt 1) (Wire.unitAt 0)) = -4 := by
  rw [gridTwos_val (W := 4) ρ _ _ (by simp [Wire.unit_val])]
  simp only [sval, val, Wire.unitAt, Expr.eval]
  decide

example (ρ : Nat → Bool) :
    sval ρ 7 (gridTwos 3 (Wire.unitAt 2) (Wire.unitAt 0) (fun _ => .lit true)) = -28 := by
  rw [gridTwos_val (W := 3) ρ _ _ (by simp [Wire.unit_val])]
  simp only [sval, val, Wire.unitAt, Expr.eval]
  decide

#print axioms divide_family
#print axioms grid_family
#print axioms val_addC_carry
#print axioms sval_sDotWord
#print axioms val_scalePower
#print axioms Bits.divide_val
#print axioms Bits.divide_cubic
#print axioms Bits.grid_optimal
#print axioms Bits.grid_cubic
#print axioms Bits.grid_width
#print axioms Bits.gridTwos_val

end CCV.Words
