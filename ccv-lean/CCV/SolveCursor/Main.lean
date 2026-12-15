import CCV.SolveCursor.Loop
import CCV.SolveCursor.Pass

namespace CCV.SolveCursor
open BuildCursor StageCursor MixedCursor MixedDag EngineCursor

variable (a : StageCursor.Alu) {z i : Nat}

def solve (m n H : E) (p : Sys Wire) : Plan Cols :=
  let W := work n H
  chain (Literal.zero W) fun x => loop (passes a) W m n p x (roundsE (n+1))

theorem solve_models (m n H : E) {p P} (hp : IntsOK z i p P) :
    Models z i (ColsOK z i) (solve a m n H p)
      (solveB (val z i m) (val z i n) (val z i H) P) := by
  dsimp only [solve, solveB]
  rw [← val_work z i n H]
  refine (Literal.zero_models (work n H)).chain fun _ _ hx => ?_
  have hk : val z i (roundsE (n+1)) = Series.rounds (val z i n + 1) := val_roundsE z i (n+1)
  rw [← hk]
  exact loop_models (passes a) (work n H) m n hp hx (roundsE (n+1)) (Nat.le_of_eq hk)

def compact (m n H : E) (p : Sys Wire) : Plan Cols := solve a m n H (pad (H+2) p)

theorem compact_models (m n H : E) {p P} (hp : IntsOK z i p P) :
    Models z i (ColsOK z i) (compact a m n H p)
      (compactB (val z i m) (val z i n) (val z i H) P) :=
  solve_models a m n H (pad_ok (H+2) hp)

def solver : MixedCursor.Solver where
  compact := compact a
  models := compact_models a

/-- The empty seed contributes no gates; the zero literal is allocated once. -/
theorem compact_size (z i : Nat) (m n H b : E) (p : Sys Wire) :
    val z i ((solver a).compact m n H p b).size = solveN (val z i n) (val z i H) := by
  change val z i (work n H) + (0 + val z i (roundsE (n+1) * passSize (work n H) n)) = _
  rw [Nat.zero_add]
  exact val_solveSize z i n H

def address (m n H b : E) (p : Sys Wire) (j t : E) : E :=
  BuildCursor.read (((solver a).compact m n H p b).out j) t

theorem val_address (m n H b : E) {p P} (hp : IntsOK z i p P) (j t : E) :
    val z i (address a m n H b p j t) =
      (compactB (val z i m) (val z i n) (val z i H) P (val z i b)).out (val z i j) (val z i t) :=
  ((compact_models a m n H hp b).out j).read t

#check (solver : StageCursor.Alu → MixedCursor.Solver)
#print axioms solve_models
#print axioms compact_models
#print axioms solver
#print axioms compact_size
#print axioms val_address

end CCV.SolveCursor
