import CCV.IndexExpr.Generator

namespace CCV.TreeCursor
open Registers Replay IndexExpr

/-- Only these finite expressions go into the control of the generator. -/
structure Loop (v : Nat) where
  key : Fin v
  load : Fin v → Expr v
  test : Expr v
  step : Fin v → Expr v
  emit : GateExpr v

namespace Loop
variable {v : Nat} (a : Loop v)

def initial (n i : Nat) : Bank v := fun j => (a.load j).eval n (start a.key i)
def advance (n : Nat) (x : Bank v) : Bank v := fun j => (a.step j).eval n x

/-- The source semantics uses natural numbers, not machine words or scratch
    registers. Only the loop heads need a polynomial invariant. -/
inductive Returns (r n : Nat) (g : Gate) : Bank v → Prop where
  | done {x} (bound : ∀ j, x j < (n+2)^r) (stop : a.test.eval n x = 0)
      (answer : a.emit.eval n x = g) : Returns r n g x
  | more {x} (bound : ∀ j, x j < (n+2)^r) (go : 0 < a.test.eval n x)
      (rest : Returns r n g (a.advance n x)) : Returns r n g x

variable {a} {r n i : Nat} {g : Gate} {x : Bank v}

/-- Proof by a simulation on mathematical descriptors. The representation
    need not be injective and the ranking function is not machine data. -/
theorem of_invariant {α : Type} (rep : α → Bank v) (rank : α → Nat) (P : α → Prop)
    (bound : ∀ u, P u → ∀ j, rep u j < (n+2)^r)
    (stop : ∀ u, P u → a.test.eval n (rep u) = 0 → a.emit.eval n (rep u) = g)
    (go : ∀ u, P u → 0 < a.test.eval n (rep u) →
      ∃ w, P w ∧ rank w < rank u ∧ a.advance n (rep u) = rep w)
    {u : α} (hu : P u) : a.Returns r n g (rep u) := by
  suffices ∀ k z, rank z = k → P z → a.Returns r n g (rep z) from this _ u rfl hu
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rintro z rfl hz
    by_cases e : a.test.eval n (rep z) = 0
    · exact .done (bound z hz) e (stop z hz e)
    obtain ⟨w, hw, lt, eq⟩ := go z hz (Nat.pos_of_ne_zero e)
    refine .more (bound z hz) (Nat.pos_of_ne_zero e) ?_
    rw [eq]
    exact ih _ lt w rfl hw

#print axioms of_invariant

end Loop
end CCV.TreeCursor
