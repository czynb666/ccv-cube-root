import CCV.MixedCursor.Parts
import CCV.MixedDigits.PathMachine
import CCV.MixedDigits.SourceBank

namespace CCV.MixedCursor
open BuildCursor IndexExpr MixedDigits

set_option autoImplicit false

structure Reader where
  job : E → E → E → E → E → E → Path.Sym 1
  reads : ∀ {z i : Nat} (m P k p r u : E), 3 ≤ val z i k+1 →
    Path.Reads z (arg i) (job m P k p r u)
      (MixedDigits.job (val z i m) (val z i P) (val z i k) (val z i p)
        (MixedStatic.column (val z i r)) (val z i u))

structure Emitter where
  emit : E → E → Scale.Wires → Nat → Path.Sym 1 → Plan Fraction
  models : ∀ {z i n : Nat} (w N : E) {a A} (h : Nat) {e : Path.Sym 1} {x : Term n},
    val z i N = n → 3 ≤ n → Scale.BankOK z i a A → Path.Reads z (arg i) e x →
    Models z i (FractionOK z i) (emit w N a h e) (Term.emit (val z i w) A h x)

end CCV.MixedCursor
