import Init

namespace CCV.Replay

/-- Little-endian value. The head of an address stack is its low bit. -/
def num : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * num bs

@[simp] theorem num_nil : num [] = 0 := rfl

theorem num_cons (b : Bool) (bs : List Bool) :
    num (b :: bs) = b.toNat + 2 * num bs := rfl

end CCV.Replay
