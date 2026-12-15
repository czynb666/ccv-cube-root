import CCV.IndexExpr.Generator
import CCV.IndexExpr.Formula
import CCV.Registers.Tree

namespace CCV.IndexExpr.Tree
open Registers Replay Generator

/-- Compile a complete, independently specified family. Leaves are padded
    internally. Both the neutral element and the internal opcode vary. -/
def leaves : Expr 1 := (Level.ceil (.ofExpr .param)).pow
def odd : Expr 1 := Rows.rounds .param % 2
def root : Expr 1 := 2 * leaves - 2
def gates : GateExpr 1 :=
  let i := Expr.idNo
  let l := 2 * (i-leaves)
  .branch i leaves
    (.branch i .param (.inp i) (.branch odd 1 (.lit false) (.lit true)))
    (.branch odd 1 (.bin .or l (l+1)) (.bin .and l (l+1)))

theorem leaf_count (n i : Nat) : leaves.eval n (arg i) = 2 ^ Registers.Tree.height n :=
  (Level.ceil (.ofExpr .param)).spec n (arg i)

theorem root_eq (n i : Nat) : root.eval n (arg i) = Registers.Tree.root n := by
  change 2 * leaves.eval n (arg i) - 2 = _
  rw [leaf_count]
  rfl

theorem gate_eq (n i : Nat) : gates.eval n (arg i) = (Registers.Tree.family n).gate i := by
  let h := Registers.Tree.height n
  let l := 2 * (i-leaves.eval n (arg i))
  have e : odd.eval n (arg i) = h % 2 :=
    congrArg (· % 2) (Rows.eval_rounds .param n (arg i))
  change (if i < leaves.eval n (arg i) then
      (if i < n then Gate.inp i else if odd.eval n (arg i) < 1 then .lit false else .lit true)
    else if odd.eval n (arg i) < 1 then .bin .or l (l+1) else .bin .and l (l+1)) = _
  have parity : h%2 = 0 ∨ h%2 = 1 := by omega
  unfold h at e parity
  rcases parity with hp | hp <;>
    simp [l, leaf_count, e, Registers.Tree.family, Registers.Tree.neutral, GenExample.op, hp]

/-- Address startup and gate generation share the larger word width. -/
def k := max (gates.exponent 2) (root.pin.exponent 2)
def work (n : Nat) := max ((root.pin.regs*k+1)*sizeBits n)
  ((k + (gates.regs*k+1) + 4) * sizeBits n)

theorem uniform : LogUniform gates.gen Registers.Tree.family k (gates.regs*k+1) :=
  gates.uniform_of_le 2 (Nat.le_max_left ..) Registers.Tree.gates Registers.Tree.inputs
    (fun n i _ => gate_eq n i)

theorem evaluate (n : Nat) (xs : List Bool) :
    let p := parameter n
    let w := k*sizeBits n
    let init := Boot.start root.pin.gen gates.gen p (word w 0)
    let out := Registers.Tree.root n
    ∃ t, Run.iter (Boot.next p xs) init t = some (.eval (final gates.gen (word w out)
      ((Registers.Tree.family n).eval xs out))) ∧
      Run.peak (Boot.next p xs) Boot.live init t ≤ work n ∧
      Boot.workspace p xs init t ≤ 9*work n+16 := by
  have hk : 0 < k := Nat.le_trans (show 0 < gates.exponent 2 from Nat.le_max_left ..)
    (Nat.le_max_left ..)
  have hi : 0 < (n+2)^2 := Nat.pow_pos (by omega)
  have hs : Yields n (k*sizeBits n) root.pin.query (start root.pin.src 0) (.inp (Registers.Tree.root n)) := by
    rw [← root_eq n 0]
    exact root.pin.at_id 2 (Nat.le_max_right ..) hi
  have boot := hs.root_run (Nat.two_pow_pos _) (param_fits n hk) (log_budget root.pin.regs k n)
  refine workspace (Boot.run (B := work n) boot (uniform.implements n) xs
    (Registers.Tree.root_lt n) (Nat.le_max_left ..) (Nat.le_trans ?_ (Nat.le_max_right ..)))
  rw [Registers.Tree.root_depth]
  conv => rhs; rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Registers.Tree.height_le n)) _

#print axioms uniform
#print axioms evaluate

end CCV.IndexExpr.Tree
