import CCV.TermCursor.Dispatch
import CCV.MixedDigits.Shape

namespace CCV.TermCursor
open BuildCursor MixedCursor MixedDigits IndexExpr
open MixedClear (Port)

set_option autoImplicit false

variable {z i n : Nat} {x : Term n} {a : Scale.Wires} {A : Bank} {tag : E}

private def fraction (w : Wire × Wire) : Fraction := ⟨w.1, w.2⟩

private theorem fraction_ok {w : Wire × Wire} {p : Port} (h : Scale.PortOK z i w p) :
    FractionOK z i (fraction w) p := ⟨h.1, h.2⟩

private theorem opcode_le (u : Term n) : Path.opcode u ≤ 8 := by cases u <;> simp [Path.opcode]

private def alias (a : Scale.Wires) : Nat → Plan Fraction
  | 1 => skip (fraction a.one)
  | 2 => skip (fraction a.dim)
  | 3 => skip (fraction a.scale)
  | _ => skip (fraction a.zero)

/-- At height zero, non-leaf opcodes also alias zero. -/
def leaf (a : Scale.Wires) (tag : E) : Plan Fraction := pick tag (alias a) 8

theorem leaf_models (W : Nat) (ha : Scale.BankOK z i a A) (ht : val z i tag = Path.opcode x) :
    Models z i (FractionOK z i) (leaf a tag) (Term.emit W A 0 x) := by
  unfold leaf
  refine pick_models (ht ▸ opcode_le x) ?_
  rw [ht]
  cases x with
  | one => exact skip_models (fraction_ok ha.one)
  | dim => exact skip_models (fraction_ok ha.dim)
  | scale => exact skip_models (fraction_ok ha.scale)
  | _ => exact skip_models (fraction_ok ha.zero)

private def operation (F : Fractions) (w N : E) (a : Scale.Wires) (p : E → Fraction) :
    Nat → Plan Fraction
  | 4 => F.neg w (fraction a.zero) (p 0)
  | 5 => skip ⟨(p 0).den, (p 0).num⟩
  | 6 => F.plus w (p 0) (p 1)
  | 7 => F.mul w (p 0) (p 1)
  | 8 => F.sum w N (fraction a.zero) p
  | k => alias a k

def layer (F : Fractions) (w N : E) (a : Scale.Wires) (tag : E) (p : E → Fraction) : Plan Fraction :=
  fill (Shape.op (.ofExpr w) (.ofExpr N)).term (pick tag (operation F w N a p) 8)

theorem layer_models (F : Fractions) (w N : E) {p : E → Fraction} {P : Nat → Port}
    (hN : val z i N = n) (ha : Scale.BankOK z i a A) (ht : val z i tag = Path.opcode x)
    (hp : Table z i (FractionOK z i) p P) :
    Models z i (FractionOK z i) (layer F w N a tag p) (Term.layerB (val z i w) A x P) := by
  subst n
  have hw : val z i (Shape.op (.ofExpr w) (.ofExpr N)).term = Term.opN (val z i w) (val z i N) :=
    (Shape.op (.ofExpr w) (.ofExpr N)).spec z (arg i)
  unfold layer Term.layerB
  refine fill_models hw ?_
  refine pick_models (ht ▸ opcode_le x) ?_
  rw [ht]
  cases x with
  | zero => exact skip_models (fraction_ok ha.zero)
  | one => exact skip_models (fraction_ok ha.one)
  | dim => exact skip_models (fraction_ok ha.dim)
  | scale => exact skip_models (fraction_ok ha.scale)
  | neg => exact F.neg_models w (fraction_ok ha.zero) (hp 0)
  | inv => exact skip_models ⟨(hp 0).den, (hp 0).num⟩
  | add => exact F.plus_models w (hp 0) (hp 1)
  | mul => exact F.mul_models w (hp 0) (hp 1)
  | sum => exact F.sum_models w N (fraction_ok ha.zero) hp

#print axioms leaf_models
#print axioms layer_models
end CCV.TermCursor
