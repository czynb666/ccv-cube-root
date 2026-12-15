import CCV.HistoryVerifier.Clock

namespace CCV.HistoryVerifier.Clock.Checks
open CCV.Replay

private def constant (t : Tag) : Gen where
  states := 1
  first := 0
  table _ _ _ _ _ := .finish t

#guard query (constant (.lit true)) [] [] 0 == some true
#guard query (constant (.lit false)) [] [] 0 == some false
#guard query (constant .inp) [] [] 0 == none
#guard query (constant (.lit true)) [] [false] 1 == none

private def seek : Gen where
  states := 1
  first := 0
  table _ _ h a _ := match a with
    | some true => .go 0 .next .pop .keep
    | some false => .go 0 .rewind .pop .keep
    | none => .finish (.lit (h.getD false))

#guard query seek [false, true] [false, true] 2 == some true
#guard query seek [false, true] [true, false] 2 == some false
#guard query seek [false, true] [false, true] 1 == none

private def transfer : Gen where
  states := 1
  first := 0
  table _ _ _ a b := match a, b with
    | some v, _ => .go 0 .stay .pop (.push v)
    | none, some _ => .go 0 .stay .keep .pop
    | none, none => .finish (.lit true)

#guard query transfer (List.replicate 62 false) [true, false, true] 3 == some true

private def both : Gen where
  states := 2
  first := 0
  table i _ _ a _ := match i.val, a with
    | 0, _ => .go 1 .stay (.push true) (.push false)
    | _, some _ => .go 1 .stay .pop .pop
    | _, none => .finish (.lit false)

#guard query both [] [] 1 == none
#guard query both [] [] 2 == some false

private def spin : Gen where
  states := 1
  first := 0
  table _ _ _ _ _ := .go 0 .stay .keep .keep

private def dirty : Gen where
  states := 1
  first := 0
  table _ _ _ _ b := match b with
    | none => .go 0 .stay .keep (.push true)
    | some _ => .finish (.lit true)

#guard query spin [] [] 0 == none
#guard query dirty [] [] 1 == none

end CCV.HistoryVerifier.Clock.Checks
