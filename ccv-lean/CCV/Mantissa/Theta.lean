import CCV.Mantissa.ThetaWord
import CCV.Mantissa.ThetaQuant
import CCV.Mantissa.ThetaCost

namespace CCV.Mantissa
open Sharing Replay

/-- The compiled output is a B-bit numerator on the same grid as the scalar stage. -/
theorem compile_thetaB_quant {G : Dag} {xs : List Bool} {w d : Nat} {ax ay : Bus}
    {x y s : Rat} (B : Nat) (hx : DivBus G w d ax) (hy : DivBus G w d ay)
    (hA : 0 < busValue G xs w ax) (hD : 0 < busValue G xs w ay) (hs : 0 < s)
    (ha : (busValue G xs w ax : Rat) = x*s) (hd : (busValue G xs w ay : Rat) = y*s) :
    let p := thetaB w B ax ay
    let q := busValue (compile G p) xs B (p G.size).out
    q < 2^B ∧ (q : Rat) / (2 : Rat)^B = Defect.quant B (Defect.theta (1/2) x y) := by
  dsimp only
  rw [(compile_thetaB B hx hy hD).eq]
  exact ⟨thetaQ_lt B _ hD, thetaQ_quant B hA hD hs ha hd⟩

#print axioms compile_thetaB_quant

end CCV.Mantissa
