import CCV.NamedCursor.BootCore

namespace CCV.NamedCursor.Bootstrap
open NamedGraph IndexExpr Replay

variable (a : MuxCursor.Code) (addr : Expr 1) (r : Nat)

def overhead := 9 * (max addr.pin.regs (a.body.regs+1) * exponent a addr r) + 25

/-- The root word stays live during gate generation. Only the four stack
    bits per level, not a whole word, are multiplied by the depth. -/
theorem work_add (z D : Nat) :
    9 * work a addr r z D + 16 ≤ overhead a addr r * sizeBits z + 36*D := by
  have ha := Nat.mul_le_mul_right (width a addr r z) (Nat.le_max_left addr.pin.regs (a.body.regs+1))
  have hg := Nat.mul_le_mul_right (width a addr r z) (Nat.le_max_right addr.pin.regs (a.body.regs+1))
  rw [Nat.add_mul, Nat.one_mul] at hg
  have hp : 0 < sizeBits z := Nat.succ_pos _
  rw [overhead, Nat.add_mul, Nat.mul_assoc 9, Nat.mul_assoc _ (exponent a addr r), work]
  unfold width at ha hg ⊢
  omega

/-- `p` and `q` charge the parameter and actual input word lengths to a
    common reference length. Neither depends on the requested root. -/
def coefficient (p q : Nat) := overhead a addr r * p + 36 * 4097 * (factor * q^3)

variable {z m w n s L p q : Nat}

theorem work_le_of_bits (s : Nat) (hz : sizeBits z ≤ p * sizeBits L)
    (ht : sizeBits (tape m w n) ≤ q * sizeBits L) :
    9 * work a addr r z (limit m w n s) + 16 ≤
      coefficient a addr r p q * Capacity.blocks s * sizeBits L^3 := by
  have hl : sizeBits L ≤ sizeBits L^3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0 < sizeBits L from Nat.succ_pos _)
      (show 1 ≤ 3 by decide)
  have hp := Nat.le_trans hl (Nat.le_mul_of_pos_left _ (Capacity.blocks_pos s))
  have h1 := Nat.mul_le_mul_left (overhead a addr r) (Nat.le_trans hz (Nat.mul_le_mul_left p hp))
  have h2 := Nat.mul_le_mul_left 36 (Nat.le_trans (latency m w n s)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left factor (Nat.pow_le_pow_left ht 3))))
  refine Nat.le_trans (work_add a addr r z _) (Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq ?_))
  rw [Nat.mul_pow, coefficient, Nat.add_mul, Nat.add_mul]
  ac_rfl

theorem bits_of_poly {x : Nat} (hx : x ≤ (z+2)^r) : sizeBits x ≤ (r+2)*sizeBits z := by
  have h := Nat.le_trans hx (polynomial_fit z r)
  have hp := Nat.two_pow_pos (r*sizeBits z)
  have h2 : 2 ≤ 2*sizeBits z := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  apply (Nat.log2_lt (show x+2 ≠ 0 by omega)).mpr
  rw [Nat.add_mul]
  refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left h2 _))
  rw [Nat.pow_add]
  omega

theorem work_le (hx : (raw m w n s).inputs ≤ (z+2)^r) :
    9 * work a addr r z (limit m w n s) + 16 ≤
      coefficient a addr r 1 (r+2) * Capacity.blocks s * sizeBits z^3 :=
  work_le_of_bits a addr r s (Nat.le_of_eq (Nat.one_mul _).symm) (bits_of_poly r hx)

theorem work_le_tape (m w n s : Nat) :
    let L := tape m w n
    9 * work a addr r L (limit m w n s) + 16 ≤
      coefficient a addr r 1 1 * Capacity.blocks s * sizeBits L^3 :=
  work_le_of_bits a addr r s (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.le_of_eq (Nat.one_mul _).symm)

#print axioms work_add
#print axioms work_le_of_bits
#print axioms bits_of_poly
#print axioms work_le
#print axioms work_le_tape

end CCV.NamedCursor.Bootstrap
