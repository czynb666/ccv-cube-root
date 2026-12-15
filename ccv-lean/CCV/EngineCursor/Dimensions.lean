import CCV.EngineCursor.Base

namespace CCV.EngineCursor
open BuildCursor IndexExpr Series SeriesDag

def roundsE (m : E) : E := (Form.ofExpr m).rounds.term

theorem val_roundsE (z i : Nat) (m : E) : val z i (roundsE m) = rounds (val z i m) :=
  (Form.ofExpr m).rounds.spec z (arg i)

private theorem count_lt (n d : Nat) :
    total (fun j => if j < d then 1 else 0) n = min n d := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih]; split <;> omega

/-- Count positions below `2^t` inside the padded matrix dimension. No
    unbounded variable exponent is needed, even for the selected stage. -/
def spanAt (m t : E) : E :=
  let j : Wire := .var 0
  .sum (Level.ceil (.ofExpr m)).pow (.iteLt j 1 1 (.iteLt j.log t.wk 1 0))

theorem val_spanAt (z i : Nat) (m t : E) (ht : val z i t ≤ rounds (val z i m)) :
    val z i (spanAt m t) = 2 ^ val z i t := by
  let j : Wire := .var 0
  have body (a : Nat) : (Expr.iteLt j 1 1 (.iteLt j.log t.wk 1 0)).eval z (push a (arg i)) =
      (if a < 2 ^ val z i t then 1 else 0) := by
    change (if a < 1 then 1 else if a.log2 < wireVal z i t.wk a then 1 else 0) = _
    rw [wk]
    by_cases ha : a = 0
    · rw [ha, ite_eq_left (by decide), ite_eq_left (Nat.two_pow_pos _)]
    · rw [ite_eq_right (by omega)]
      simp only [Nat.log2_lt ha]
  unfold spanAt val
  rw [Expr.eval, funext body, count_lt]
  exact Nat.min_eq_right (by
    rw [(Level.ceil (.ofExpr m)).spec]
    exact Nat.pow_le_pow_right (by decide) ht)

private def doubleCost {v : Nat} (W m : Form v) : Form v :=
  let dot := Sizes.zdot W m
  let cell := dot + (dot + (Sizes.wires W + Sizes.add (.ceil W) W))
  Form.named (fun z s => dblN (W.val z s) (m.val z s)) (m * (m * cell))

def doubleD (B m : E) : E := (doubleCost (.ofExpr (w B m)) (.ofExpr m)).term

theorem val_doubleD (z i : Nat) (B m : E) :
    val z i (doubleD B m) = dblN (width (val z i B) (val z i m)) (val z i m) := by
  rw [← val_w]
  exact (doubleCost (.ofExpr (w B m)) (.ofExpr m)).spec z (arg i)

private def columnCost {v : Nat} (B m : Form v) : Form v :=
  let W := Sizes.width B m
  let masked := Sizes.zdot W B + Sizes.choose W
  let inv := m * masked + (Sizes.zsum W m + Sizes.sub (.ceil W) W)
  let row := inv + (Sizes.choose W + Sizes.choose W)
  let rhs := W + (W + (W + m * row))
  Form.named (fun z s => Table.stepN (B.val z s) (m.val z s)) (rhs + m * Sizes.zdot W m)

def columnD (B m : E) : E := (columnCost (.ofExpr B) (.ofExpr m)).term

theorem val_columnD (z i : Nat) (B m : E) :
    val z i (columnD B m) = Table.stepN (val z i B) (val z i m) :=
  (columnCost (.ofExpr B) (.ofExpr m)).spec z (arg i)

#print axioms val_spanAt
#print axioms val_doubleD
#print axioms val_columnD

end CCV.EngineCursor
