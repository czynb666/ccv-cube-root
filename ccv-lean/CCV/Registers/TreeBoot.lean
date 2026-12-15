import CCV.Registers.Tree
import CCV.Registers.Start
import CCV.Registers.Cover

namespace CCV.Registers.Tree

open CCV.Replay CCV.Generator

def gen := a.gen j

theorem uniform : LogUniform gen family 2 7 :=
  Query.uniform k_pos gates inputs query

/-- No height or root address is preloaded. Decrement before doubling so
    the intermediate value is bounded even when `2*M` does not fit. -/
def rootProgram : Query 1 := .pre (.cover 0 .param) <|
  .pre (.dec 0) <| .pre (.add 0 (.reg 0) (.reg 0) false) (.inp 0)

def rootGen := rootProgram.gen 0

theorem root_query (n : Nat) :
    Yields n (2*sizeBits n) rootProgram (start 0 0) (.inp (root n)) := by
  have hw := Nat.lt_of_lt_of_le (root_lt n) (Nat.le_trans (gates n) (polynomial_fit n k))
  have hc : 2^height n < 2^(2*sizeBits n) := by
    apply Nat.pow_lt_pow_right (by decide)
    have := height_le n
    have : 0 < sizeBits n := Nat.succ_pos _
    omega
  have eq : root n = (2^height n - 1) + (2^height n - 1) := by
    unfold root GenExample.root; omega
  rw [eq] at hw ⊢
  exact .pre (Runs.cover (x := .param) (by intro e; cases e) hc)
    (.pre .sub (.pre (.add hw) .inp))

def initial (n : Nat) := Boot.start rootGen gen (parameter n) (word (2*sizeBits n) 0)

theorem run (n : Nat) (x : List Bool) :
    Run (Boot.next (parameter n) x) Boot.live (13*sizeBits n) (initial n)
      (.eval (final gen (word (2*sizeBits n) (root n)) ((family n).eval x (root n)))) := by
  have r := (root_query n).root_run (Nat.two_pow_pos _) (param_fits n (by decide))
    (Nat.le_refl _)
  have h : 0 < sizeBits n := Nat.succ_pos _
  exact Boot.run r (uniform.implements n) x (root_lt n) (by omega)
    (by rw [root_depth]; have := height_le n; omega)

theorem evaluate (n : Nat) (x : List Bool) :
    let B := 13*sizeBits n
    ∃ v t, (v = !(neutral n) ↔ ∃ i, i < n ∧ x[i]?.getD false = !(neutral n)) ∧
      Run.iter (Boot.next (parameter n) x) (initial n) t =
        some (.eval (final gen (word (2*sizeBits n) (root n)) v)) ∧
      Run.peak (Boot.next (parameter n) x) Boot.live (initial n) t ≤ B ∧
      Boot.workspace (parameter n) x (initial n) t ≤ 9*B+16 := by
  obtain ⟨t, e, h⟩ := workspace (run n x)
  exact ⟨(family n).eval x (root n), t, root_hit n x, e, h⟩

theorem solve (n : Nat) (x : List Bool) :
    Boot.solve rootGen gen (parameter n) x (word (2*sizeBits n) 0)
      (Boot.accessible (run n x) rfl) = some ((family n).eval x (root n)) :=
  Boot.solve_eq (run n x)

#print axioms uniform
#print axioms root_query
#print axioms evaluate
#print axioms solve

end CCV.Registers.Tree
