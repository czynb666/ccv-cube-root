import CCV.MixedDigits.SourceLeaves
import CCV.MixedStatic.Address

namespace CCV.MixedDigits.Scale
open Sharing MixedCoefficients MixedCoefficients.Ports IndexExpr Replay
open MixedStatic (wire digit entry_bit)

variable {j B i L : Nat}

def graph (B j : Nat) := fromInputs 0 (scaleB B j)

def addr (b B j : Nat) (den : Bool) (i : Nat) :=
  (if den then b + powerN B j else b) + scalePowerN j + i

theorem power_size (B j : Nat) (c : Bool) (b : Nat) :
    (powerB B j c b).size = powerN B j := by
  simp only [powerB, seqB, lowB_size, scalePowerB_size, powerN]

theorem power_wire (B j : Nat) (c : Bool) (b i : Nat) :
    (powerB B j c b).out i = b + scalePowerN j + i := by
  simp only [powerB, seqB, scalePowerB_size, lowB, patches, parB, patch, root,
    show slots 0 = 1 by rfl, Nat.mul_one, Nat.sub_self, Nat.add_zero]

theorem wire_eq (b B j : Nat) (den : Bool) (i : Nat) :
    wire (scaleB B j b).out den i = addr b B j den i := by
  cases den <;> simp only [wire, addr, scaleB, pairB, seqB, pureB, power_size, power_wire,
    Bool.false_eq_true, ite_false, ite_true]

theorem size_eq (B j : Nat) : (graph B j).size = scaleN B j := by
  change 0 + (scaleB B j 0).size = _
  rw [scale_size, Nat.zero_add]

theorem safe (hB : 4*j ≤ B) : Safe 0 (scaleB B j 0) :=
  (compile_spec (d := inputsDag 0) (x := [])
    (scale_spec (ρ := inputEnv []) (d := 0) hB)).2.1

/-- The actual output wires of the fraction, including the two guard bits. -/
theorem graph_bit (hB : 4*j ≤ B) (den : Bool) (hi : i < B+2) :
    let a := addr 0 B j den i
    a < (graph B j).size ∧ (graph B j).depth a ≤ scaleD j ∧
      (graph B j).eval [] a = digit B (fscale j) den i := by
  have e := (compile_spec (d := inputsDag 0) (x := [])
    (scale_spec (ρ := inputEnv []) (d := 0) hB)).2.2.2
  have h := entry_bit e den hi
  change Bit (dagTrace (graph B j) []) _ (0+scaleN B j) (0+scaleD j)
    (wire (scaleB B j 0).out den i) _ at h
  rw [wire_eq, Nat.zero_add, Nat.zero_add, ← size_eq] at h
  exact ⟨h.lt, h.depth, h.eval⟩

theorem size_poly {B J : Nat → Nat} (hb : Poly B) (hj : Poly J) :
    Poly (fun n => (graph (B n) (J n)).size) := by
  simp only [size_eq]
  exact scaleN_poly hb hj

theorem depth_log (j : Nat) : scaleD j ≤ 18*(4*sizeBits j)^3 := by
  have hp : j+2 < 2^sizeBits j := Nat.lt_log2_self
  have hs : 0 < sizeBits j := Nat.succ_pos _
  apply scaleD_bound (by omega)
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 3 + sizeBits j ≤ 4*sizeBits j))
  rw [Nat.pow_add]
  omega

variable {v : Nat}

/-- Compile the actual allocation, using the same height for all three trees. -/
def footprint (J : Form v) : Form v :=
  let w := 4*J+1
  let H := Level.bits (2*w)
  Form.named (fun z s => scalePowerN (J.val z s)) (2+(H.span-1)*Sizes.times H w)

def readout (b B J D I : Expr v) : Expr v :=
  let n := (footprint (.ofExpr J)).term
  (.iteLt D 1 b (b+(n+(B+2))) : Expr v) + n + I

theorem readout_eval (b B J D I : Expr v) (z : Nat) (s : Registers.Bank v) {den : Bool}
    (hd : D.eval z s = den.toNat) :
    (readout b B J D I).eval z s = wire (scaleB (B.eval z s) (J.eval z s) (b.eval z s)).out
      den (I.eval z s) := by
  let p := footprint (.ofExpr J)
  have hn : p.term.eval z s = scalePowerN (J.eval z s) := p.spec z s
  rw [wire_eq]
  change (if D.eval z s < 1 then b.eval z s else b.eval z s+(p.term.eval z s+(B.eval z s+2))) +
    p.term.eval z s + I.eval z s = _
  rw [hn, hd, addr, powerN, lowN_eq]
  cases den <;> rfl

end CCV.MixedDigits.Scale
