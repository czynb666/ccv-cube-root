import CCV.ScaleCursor.Shape

namespace CCV.ScaleCursor
open BuildCursor StageCursor MixedCursor

variable (U : Alu) (R : Arithmetic)

def scale (m L b p w : E) (a : Wire) (q k : E) : Plan Wire :=
  let W := tempE m L b p w
  chain (R.product W (cover (2*(L*m))) (widthE (L*m) b) k (fun _ => a)) (U.push W q)

theorem scale_models {z i : Nat} (m L b p w q k : E) {a A} (ha : BusOK z i a A) :
    Models z i (BusOK z i) (scale U R m L b p w a q k)
      (MixedTail.scaleB (val z i m) (val z i L) (val z i b) (val z i p) (val z i w) A
        (val z i q) (val z i k)) := by
  dsimp only [scale, MixedTail.scaleB]
  rw [← val_tempE z i m L b p w]
  let W := tempE m L b p w
  have hf : ColsOK z i (fun _ => a) (fun _ => A) := fun _ => ha
  have hp := R.product_models W (widthE (L*m) b) k (cover_eq z i (2*(L*m))) hf
  rw [val_widthE] at hp
  exact hp.chain fun _ _ hx => U.push_models W q hx

/-- The old constant uses the same product tree, with all factors active. -/
def coeff (m L b p w : E) (a : Wire) (j t : E) : Plan Wire :=
  let n := 2*(L*m)
  scale U R m L b p w a (.iteLt t L (p+3*(L-(t+1))) (3*L))
    (.iteLt t L (n-weightE m (t*m+j)) n)

private theorem val_iteLt (z i : Nat) (t L x y : E) :
    val z i (.iteLt t L x y) = if val z i t < val z i L then val z i x else val z i y := rfl

theorem coeff_models {z i : Nat} (m L b p w j t : E) {a A} (ha : BusOK z i a A) :
    Models z i (BusOK z i) (coeff U R m L b p w a j t)
      (MixedTail.coeffB (val z i m) (val z i L) (val z i b) (val z i p) (val z i w) A
        (val z i j) (val z i t)) := by
  dsimp only [coeff, MixedTail.coeffB]
  refine (congrArg (Models z i (BusOK z i) _) ?_).mp (scale_models U R m L b p w _ _ ha)
  rw [val_iteLt, val_iteLt]
  split <;> rfl

def denom (m L b p w : E) (a : Wire) : Plan Wire :=
  scale U R m L b p w a (p+3*L) (2*(L*m))

theorem denom_models {z i : Nat} (m L b p w : E) {a A} (ha : BusOK z i a A) :
    Models z i (BusOK z i) (denom U R m L b p w a)
      (MixedTail.denomB (val z i m) (val z i L) (val z i b) (val z i p) (val z i w) A) :=
  scale_models U R m L b p w (p+3*L) (2*(L*m)) ha

#print axioms scale_models
#print axioms coeff_models
#print axioms denom_models

end CCV.ScaleCursor
