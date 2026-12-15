import CCV.MixedSchedule.BootChunk

namespace CCV.SeedCursor
open Lift.Mixed Spin

variable {n : Nat}

inductive Cell (n : Nat) where
  | one | two
  | raw (f : Form n)
  | shift (f : Form n)
  | reverse (f : Form n)

def Cell.mat : Cell n → Mat n
  | .one => scalar 1
  | .two => scalar (1+1)
  | .raw f => Spin.Mixed.rawUnit f
  | .shift f => add (Spin.Mixed.rawUnit f) (scalar 1)
  | .reverse f => inv (add (Spin.Mixed.rawUnit f) (scalar 1))

def formKey : Form n → Nat
  | .neg => 0
  | .dual => 1
  | .meet => 2
  | .join => 3
  | .pack .. => 4
  | .splitP _ => 5
  | .splitQ _ => 6

def Cell.key : Cell n → Nat
  | .one => 1
  | .two => 2
  | .raw f => 3+3*formKey f
  | .shift f => 4+3*formKey f
  | .reverse f => 5+3*formKey f

def Cell.Labels (u : Cell n) (i j : Nat) : Prop :=
  match u with
  | .raw (.pack a b) | .shift (.pack a b) | .reverse (.pack a b) => i = a.val ∧ j = b.val
  | _ => True

def rawRows (f : Form n) : List (Cell n) :=
  match f with
  | .dual => [.one, .raw f]
  | .meet => [.one, .one, .two, .raw f]
  | .splitP _ => [.one, .one, .raw f]
  | _ => [.raw f]

def outRows (f : Form n) : List (Cell n) :=
  rawRows f ++ [.one, .shift f, .reverse f, .one, .one, .one]

def rows : Model.Gate n → List (Cell n)
  | .pad | .drop _ | .copy _ => []
  | .input _ | .const _ | .load _ => [.one, .one, .one]
  | .perm .. => [.one]
  | .neg _ => outRows .neg
  | .dual _ => outRows .dual
  | .cmp .. | .meetJoin .. => outRows .meet ++ outRows .join
  | .pack i j _ _ => outRows (.pack i j)
  | .split i _ => outRows (.splitP i) ++ outRows (.splitQ i)

end CCV.SeedCursor
