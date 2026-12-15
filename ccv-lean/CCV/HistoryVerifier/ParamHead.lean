import CCV.HistoryVerifier.Static

namespace CCV.HistoryVerifier.ParamHead
open Replay

/-- The suffixes below are positions on the two physical sources. The
    marker, payload bit, and source selection take only finite control. -/
inductive Pos where
  | mark (x : List Bool)
  | payload (b : Bool) (x : List Bool)
  | witness (y : List Bool)

def symbol : Pos → Option Bool
  | .mark [] => some false
  | .mark (_::_) => some true
  | .payload b _ => some b
  | .witness y => y.head?

def advance (y : List Bool) : Pos → Pos
  | .mark [] => .witness y
  | .mark (b::xs) => .payload b xs
  | .payload _ xs => .mark xs
  | .witness r => .witness r.tail

def move (x y : List Bool) (p : Pos) : Gen.Move → Pos
  | .stay => p
  | .next => advance y p
  | .rewind => .mark x

def view (y : List Bool) : Pos → List Bool
  | .mark xs => xs.flatMap (fun b => [true,b]) ++ false :: y
  | .payload b xs => b :: (xs.flatMap (fun a => [true,a]) ++ false :: y)
  | .witness r => r

def located (x y : List Bool) : Pos → Prop
  | .mark xs | .payload _ xs => xs ∈ Cover.suffixes x
  | .witness r => r ∈ Cover.suffixes y

theorem start (e : Instance) (y : List Bool) : located e.x y (.mark e.x) ∧
    view y (.mark e.x) = e.params y := ⟨Cover.mem_suffixes _, rfl⟩

theorem read (y : List Bool) (p : Pos) : symbol p = (view y p).head? := by
  cases p with
  | mark xs => cases xs <;> rfl
  | _ => rfl

theorem correspondence (e : Instance) (y : List Bool) (p : Pos) (m : Gen.Move)
    (h : located e.x y p) : located e.x y (move e.x y p m) ∧
      view y (move e.x y p m) = m.read (e.params y) (view y p) := by
  cases m with
  | rewind => exact start e y
  | stay => exact ⟨h, rfl⟩
  | next =>
    cases p with
    | mark xs =>
      cases xs with
      | nil => exact ⟨Cover.mem_suffixes _, rfl⟩
      | cons a xs => exact ⟨Cover.tail_mem (ys := a::xs) h, rfl⟩
    | payload => exact ⟨h, rfl⟩
    | witness r => exact ⟨Cover.tail_mem (ys := r) h, rfl⟩

#print axioms read
#print axioms correspondence

end CCV.HistoryVerifier.ParamHead
