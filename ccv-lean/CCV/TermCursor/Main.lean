import CCV.TermCursor.Child
import CCV.TermCursor.Layer

namespace CCV.TermCursor
open BuildCursor MixedCursor MixedDigits IndexExpr

set_option autoImplicit false

def stride (w N : E) (h : Nat) : E := (Shape.allocation (.ofExpr w) (.ofExpr N) h).term

theorem stride_eq (z i : Nat) (w N : E) (h : Nat) :
    val z i (stride w N h) = Term.cost (val z i w) (val z i N) h :=
  ((Shape.allocation (.ofExpr w) (.ofExpr N) h).spec z (arg i)).trans
    (Shape.allocation_eq (.ofExpr w) (.ofExpr N) h z (arg i))

/-- Unroll only the static height. Each child lane receives a new path reader. -/
def emit (F : Fractions) (w N : E) (a : Scale.Wires) : Nat → Path.Sym 1 → Plan Fraction
  | 0, e => leaf a (e N 0 0)
  | h+1, e => chain (tabulate N (stride w N h) fun t => emit F w N a h (child e t))
      (layer F w N a (e N 0 0))

theorem emit_models (F : Fractions) {z i n : Nat} (w N : E) {a A} (h : Nat)
    {e : Path.Sym 1} {x : Term n} (hN : val z i N = n) (hn : 3 ≤ n)
    (ha : Scale.BankOK z i a A) (he : Path.Reads z (arg i) e x) :
    Models z i (FractionOK z i) (emit F w N a h e) (Term.emit (val z i w) A h x) := by
  subst n
  induction h generalizing e x with
  | zero => exact leaf_models _ ha (he N 0 0 rfl)
  | succ h ih =>
    rw [emit, Term.emit]
    refine Models.chain (R := Table z i (FractionOK z i)) ?_ (fun _ _ hp =>
      layer_models F w N rfl ha (he N 0 0 rfl) hp)
    rw [← stride_eq z i w N h]
    refine tabulate_models (fun t => ih (child_reads hn he t)) ?_
    intro t _ b
    rw [Term.emit_size, stride_eq]

def emitter (F : Fractions) : Emitter where
  emit := emit F
  models := emit_models F

#check (emitter : CCV.MixedCursor.Fractions → CCV.MixedCursor.Emitter)
#print axioms stride_eq
#print axioms emit_models
#print axioms emitter
end CCV.TermCursor
