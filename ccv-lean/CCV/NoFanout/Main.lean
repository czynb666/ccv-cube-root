import CCV.NoFanout.Archive

namespace CCV.NoFanout

open CCV.Model

private def resultDist (gs : List (Gate 3)) (x y : Nat → Bool) : Option Nat := do
  let s ← run x gs
  let t ← run y gs
  return liveDist s t

-- All thirteen gate forms. The live outputs at 20 and 22 are the bit and true.
private def route : List (Gate 3) :=
  [.input 7, .const false, .pack 0 1 0 2, .load .top, .meetJoin 4 6, .drop 9,
   .dual 8, .perm id 12, .split 0 14, .cmp 16 17, .neg 18, .copy 19, .pad]

example : WellTyped route := by decide

example (b : Bool) : ∃ s, run (fun _ => b) route = some s ∧
    LiveBit s 20 b ∧ LiveBit s 22 true := by
  cases b <;> refine ⟨_, rfl, ?_, ?_⟩ <;> exact ⟨⟨⟨_, rfl⟩, by decide⟩, rfl⟩

example : resultDist route (fun _ => false) (fun _ => true) = some 1 := by decide

-- Splitting two distinct atoms along a third one loses their entire distance.
example : resultDist [.input 0, .input 1, .pack 0 1 0 2]
    (· == 0) (· == 1) = some 2 := by decide

example : resultDist [.input 0, .input 1, .pack 0 1 0 2, .split 2 4]
    (· == 0) (· == 1) = some 0 := by decide

-- The archive retains both values but port 0 has been consumed.
example (x : Nat → Bool) :
    (run (N := 3) x [.input 5, .copy 0]).map (fun s => (s.out 0, s.out 2, s.used)) =
      some (some (.bit (x 5)), some (.bit (x 5)), [0]) := rfl

example (x : Nat → Bool) : run (N := 3) x [.input 5, .copy 0, .copy 0] = none := rfl

example : resultDist [.input 5, .copy 0] (fun _ => false) (fun _ => true) = some 1 := by decide

example : resultDist [.input 5, .input 5] (fun _ => false) (fun _ => true) = some 2 := by decide

example (a : Plane 3) (post : List (Gate 3)) (x : Nat → Bool) {p q : Nat} (hpq : p ≠ q) :
    ¬ ∀ b : Bool, ∃ s, run x (.load a :: .const b :: post) = some s ∧
      LiveBit s p b ∧ LiveBit s q b := no_const_fanout [.load a] post x hpq

#print axioms gate_bound
#print axioms event_balance
#print axioms step_bound
#print axioms steps_nonexpansive
#print axioms run_bound
#print axioms run_nonexpansive
#print axioms single_influence
#print axioms no_fanout
#print axioms run_no_fanout
#print axioms no_const_fanout
#print axioms named_dist
#print axioms named_nonexpansive
#print axioms external_reloads

end CCV.NoFanout
