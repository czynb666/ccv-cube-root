import CCV.InverseCursor.Route
import CCV.BuildCursor.Arith

namespace CCV.InverseCursor
open BuildCursor MixedCursor IndexExpr MixedInvRoute

set_option autoImplicit false

def routeSize (m P k : E) : E := (MixedRoots.Coeff.route (.ofExpr m) (.ofExpr P) (.ofExpr k)).term

theorem val_routeSize (z i : Nat) (m P k : E) :
    val z i (routeSize m P k) = routeN (val z i m) (val z i P) (val z i k) :=
  MixedRoots.Coeff.eval_route (.ofExpr m) (.ofExpr P) (.ofExpr k) z (arg i)

/-- The two mask words are the final two blocks. Their addresses do not
    require the parent table, a particular column, or the probe operands. -/
private def maskPorts (B stop : E) : Fraction :=
  let n := (Sizes.choose (.ofExpr (B+2))).term
  let s : E := .lit (Sharing.slots 3)
  ⟨roots s (stop-(n+n)), roots s (stop-n)⟩

private theorem maskPorts_ok {z i b : Nat} (B stop : E) (hs : val z i stop = b + maskN (val z i B)) :
    FractionOK z i (maskPorts B stop) (maskRoot (val z i B) b) := by
  let n := (Sizes.choose (.ofExpr (B+2))).term
  have hn : val z i n = Sharing.chooseN (val z i B+2) :=
    (Sizes.choose (.ofExpr (B+2))).spec z (arg i)
  have h : val z i stop = b + (val z i n + val z i n) := by rw [hn]; exact hs
  have hnum : val z i (stop-(n+n)) = b := by
    change val z i stop - (val z i n + val z i n) = _
    rw [h, Nat.add_sub_cancel]
  have hden : val z i (stop-n) = b + Sharing.chooseN (val z i B+2) := by
    change val z i stop - val z i n = _
    rw [h, ← Nat.add_assoc, Nat.add_sub_cancel, hn]
  let s : E := .lit (Sharing.slots 3)
  have hu := roots_ok s (stop-(n+n)) z i
  have hv := roots_ok s (stop-n) z i
  rw [hnum] at hu
  rw [hden] at hv
  exact ⟨hu,hv⟩

def routePorts (m P k b : E) : Fraction :=
  pick P 1 (empty b).out (maskPorts (prec P k) (b+routeSize m P k))

theorem routePorts_ok (z i : Nat) (m P k b : E) :
    FractionOK z i (routePorts m P k b) (routeOut (val z i m) (val z i P) (val z i k) (val z i b)) := by
  unfold routePorts routeOut
  apply pick_ok
  · intro h
    rw [ite_eq_left (Nat.lt_one_iff.mp h)]
    exact (empty_models z i b).out
  · intro h
    have hp : val z i P ≠ 0 := mt Nat.lt_one_iff.mpr h
    rw [ite_eq_right hp, kernelOut, ← val_prec z i P k]
    apply maskPorts_ok
    change val z i b + val z i (routeSize m P k) = _
    rw [val_routeSize, routeN, ite_eq_right hp, kernelN, val_prec]
    simp only [Nat.add_assoc]

#print axioms val_routeSize
#print axioms routePorts_ok

end CCV.InverseCursor
