import CCV.BuildCursor.PostGate
import CCV.Sharing.DivSize

namespace CCV.DivCursor
open Sharing BuildCursor.Post

def pickRoot (b : Nat) : Bus := fun j => root (b+j*slots 3) 3

/-- `a` counts leaves in allocation order, which is descending logical order.
    The first child occupies the high half and ends just before the low half. -/
structure PickLaw : Prop where
  out : ∀ (t : Nat) (test : Bus) (f : Nat → Bus) (k lo b : Nat),
    (divPickB t test f k lo b).out =
      result (2^k) (chooseN t) (b+divPickN t k) pickRoot (f lo)
  gate : ∀ {k j u a r t : Nat}, Hit (2^k) j u a → r < chooseN t →
    ∀ (test : Bus) (f : Nat → Bus) (lo b : Nat),
    (divPickB t test f k lo b).gate (j*chooseN t+r) =
      (chooseB t (test (lo+(2^k-a-u)))
        (result u (chooseN t) (b+j*chooseN t-(u-1)*chooseN t) pickRoot (f (lo+(2^k-a-u))))
        (result u (chooseN t) (b+j*chooseN t) pickRoot (f (lo+(2^k-a-2*u))))
        (b+j*chooseN t)).gate r

end CCV.DivCursor
