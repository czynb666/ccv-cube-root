import CCV.TreeCursor.Balanced

namespace CCV.TreeCursor.Patch
open Registers Replay IndexExpr

def embed : GateExpr 1 → GateExpr 6
  | .lit c => .lit c
  | .inp i => .inp (lift i)
  | .bin op a b => .bin op (lift a) (lift b)
  | .branch l r t f => .branch (lift l) (lift r) (embed t) (embed f)

theorem eval_embed (g : GateExpr 1) (z : Nat) (x : Bank 6) :
    (embed g).eval z x = g.eval z (arg (x 0)) := by
  induction g with
  | lit => rfl
  | inp => rw [embed, GateExpr.eval, eval_lift]; rfl
  | bin => rw [embed, GateExpr.eval, eval_lift, eval_lift]; rfl
  | branch l r t f it iF => rw [embed, GateExpr.eval, eval_lift, eval_lift, it, iF]; rfl

def straight (g : GateExpr 1) : Patch where
  conj := false
  len := 0
  cells := 0
  base := 0
  pos := 0
  leaf := .lit false
  bypass := 1
  direct := embed g

theorem straight_matches (g : GateExpr 1) (z i : Nat) :
    (straight g).Matches z i (g.eval z (arg i)) :=
  .direct Nat.zero_lt_one (eval_embed g z ((straight g).startFrame z i))

#print axioms eval_embed
#print axioms straight_matches

end CCV.TreeCursor.Patch
