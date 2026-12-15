import CCV.ScaleCursor.Shape

namespace CCV.ScaleCursor
open BuildCursor StageCursor MixedCursor

variable (U : Alu) (D : Divider) (R : Arithmetic)

/-- The quotient occupies leaf zero. Inactive lanes still emit the product
    tree and use its sign pin at every position of the second operand. -/
def lane (m n b j t : E) (a : Wire) (p : Fraction) : Plan Wire :=
  let W := widthE n b
  let e := weightE m j
  chain (U.low W (b+2) p.den) fun den =>
  chain (D.divide W a den) fun q =>
  chain (R.product W (cover (2*n+2)) W (e-t-1+1) (fun k => selectBus k 1 q a)) fun x =>
  signedMul (cover (2*W)) W (signPad (b+2) 0 p.num)
    (selectBus t e x (read x (W-1)).wk)

theorem lane_models {z i : Nat} (m n b j t : E) {a A p P}
    (ha : BusOK z i a A) (hp : FractionOK z i p P) :
    Models z i (BusOK z i) (lane U D R m n b j t a p)
      (MixedClear.laneB (val z i m) (val z i n) (val z i b) (val z i j) (val z i t) A P) := by
  dsimp only [lane, MixedClear.laneB]
  rw [← val_widthE z i n b, ← val_weightE z i m j]
  let W := widthE n b
  let e := weightE m j
  refine (U.low_models W (b+2) hp.den).chain fun _ _ hden => ?_
  refine (D.models W ha hden).chain fun q Q hq => ?_
  have hf : ColsOK z i (fun k => selectBus k 1 q a) (fun k => if k = 0 then Q else A) := by
    intro k
    simpa only [show val z i 1 = 1 from rfl, Nat.lt_one_iff] using selectBus_ok k 1 hq ha
  refine (R.product_models W W (e-t-1+1) (cover_eq z i (2*n+2)) hf).chain fun x X hx => ?_
  have hs : BusOK z i (read x (W-1)).wk (fun _ => X (val z i W - 1)) :=
    fun k => (wk z i k _).trans (hx.read (W-1))
  exact signedMul_models W (cover_eq z i (2*W)) (signPad_ok (b+2) 0 hp.num)
    (selectBus_ok t e hx hs)

#print axioms lane_models

end CCV.ScaleCursor
