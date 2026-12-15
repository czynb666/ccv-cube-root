import CCV.IndexExpr.PortMachine
import CCV.IndexExpr.Route
import CCV.IndexExpr.Tree
import CCV.Registers.Cache

namespace CCV.IndexExpr.Checks
open Registers Replay

def triangle : Expr 1 := .sum .param (.sum (.var 0) (.var 2))
def euclid : Expr 1 := (Expr.idNo / .param) * .param + (Expr.idNo % .param)

theorem nested_run : triangle.Returns 1 4 5 30 := by
  have h := triangle.returns 1 (n := 4) (i := 5) (by decide)
  have e : triangle.eval 4 (arg 5) = 30 := by decide +kernel
  rwa [e] at h

example : (triangle.subst (fun _ => Expr.idNo + 1)).eval 4 (arg 4) = 30 := by decide +kernel
example : (Expr.iteLt 4 2 (Expr.lit 0) ((3 : Expr 0)-8)).eval 0 (fun _ => 0) = 0 := by decide
example : (Port.flag.request 123 0 0 999) = 0 := by decide

/-- Three records, two address bits, one external bit; the last port.
    The query carries cap 3 even though the supplied cap is 999. -/
theorem sample_value : Port.selector.eval 22 (arg 2117033) =
    SeriesDag.Encoded.valuePin 2 3 1 999 5 :=
  Port.eval_selector (q := .value 5) (n := 3) 2 1 999 (show 5 < 2*3 by decide)

example : Port.selector.eval 22 (arg 2117032) = SeriesDag.Encoded.present 2 3 1 5 := by
  decide +kernel

example : Port.selector.eval 0 (arg 0) = RowLayout.flag 123 0 0 := by decide +kernel

/-- Tests only. Execute the compiled transitions while independently measuring
    their stack peak. A timeout fails the test; proofs do not use this driver. -/
private def trace (g : Gen) : Nat → g.Cfg → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel+1, cfg, high =>
    let h := max high (g.cost cfg)
    match g.step cfg with
    | some cfg' => trace g fuel cfg' h
    | none => match cfg with
      | .stopped .inp out => some (num out, h)
      | _ => none

private def exercise (e : Expr 1) (cases : List (Nat × Nat × Nat)) : IO Unit := do
  let a := e.pin
  let g := Cache.machine (a.query.program a.src)
  for (n, i, expected) in cases do
    let w := a.width 1 n
    let observed := trace g 1000000 (g.start (parameter n) none (word w i)) 0
    unless observed == some (expected, a.regs*w+1) do
      throw (IO.userError s!"at {n},{i}: got {repr observed}, expected {expected} and peak {a.regs*w+1}")
    IO.println s!"n={n} id={i} out={expected} peak={a.regs*w+1}"

#eval exercise triangle [(0,1,0), (3,4,12), (4,5,30)]
#eval exercise euclid [(0,1,1), (3,4,4), (5,5,5)]
#eval exercise Expr.idNo.log [(0,0,0), (7,7,2), (7,8,3)]
#eval exercise Expr.idNo.top [(0,0,1), (7,7,4), (7,8,8)]
#eval (Port.k, Port.d)

private def checkBank : IO Unit := do
  let e := (Sizes.bank (.ofExpr (.param : Expr 1)) (.ofExpr Expr.idNo)).term
  for (m, h) in [(0, 0), (11, 1), (33, 3)] do
    let actual := e.eval m (arg h)
    unless actual == SeriesDag.Dynamic.runN m h do
      throw (IO.userError s!"stage mismatch at {m},{h}")
    IO.println s!"m={m} h={h} bank bits={actual.log2 + 1}"

#eval checkBank

#print axioms nested_run
#print axioms sample_value
#print axioms Cache.exact

end CCV.IndexExpr.Checks
