import CCV.Registers.Cache
import CCV.Registers.TreeBoot
import CCV.Registers.PostBoot
import CCV.Registers.NegBoot

namespace CCV.Registers

open CCV.Replay CCV.Generator

namespace Tree

def compute (n : Nat) (x : List Bool) :=
  Cache.solve (rootProgram.program 0) (a.program j) (parameter n) x (word (2*sizeBits n) 0)
    (Boot.accessible (run n x) rfl)

theorem compute_eq (n : Nat) (x : List Bool) : compute n x = some ((family n).eval x (root n)) :=
  (Cache.solve_eq ..).trans (solve n x)

theorem compute_iff (n : Nat) (x : List Bool) :
    compute n x = some (!(neutral n)) ↔ ∃ i, i < n ∧ x[i]?.getD false = !(neutral n) := by
  rw [compute_eq, Option.some.injEq]
  exact root_hit n x

#print axioms compute_iff

end Tree

namespace Post

def compute (op : Op) (n i : Nat) (x : List Bool) (hi : i < n) :=
  Cache.solve (rootProgram.program addr) ((program op).program addr) (parameter n) x (word (3*sizeBits n) i)
    (Boot.accessible (run op x hi) rfl)

theorem compute_eq (op : Op) (n i : Nat) (x : List Bool) (hi : i < n) :
    compute op n i x hi = some (reduce op x n i (Series.rounds n) 0) :=
  (Cache.solve_eq ..).trans (solve op x hi)

#print axioms compute_eq

end Post

namespace Neg

def compute (n i : Nat) (x : List Bool) (hi : i < n) :=
  Cache.solve (rootProgram.program 0) (program.program 0) (parameter n) x (word (6*sizeBits n) i)
    (Boot.accessible (run x hi) rfl)

theorem compute_eq (n i : Nat) (x : List Bool) (hi : i < n) :
    compute n i x hi = some (result (Series.rounds n) n (x[i]?.getD false)) :=
  (Cache.solve_eq ..).trans (solve x hi)

#print axioms compute_eq

end Neg

end CCV.Registers
