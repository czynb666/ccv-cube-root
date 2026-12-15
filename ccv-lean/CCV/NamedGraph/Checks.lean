import CCV.NamedGraph.Main

namespace CCV.NamedGraph
open Encoding.Extra Encoding.Extra.Named

theorem solve_tape {m w n : Nat} (b : Data m w n) (s : Nat) :
    solve m w n s (List.ofFn b.bits) = answer s b := by
  have ok := (flag_spec b s).2
  have hl : (List.ofFn b.bits).length = tape m w n := List.length_ofFn
  rw [solve]
  cases h : decode s b with
  | none =>
    have no : ¬ (net m w n s).eval (List.ofFn b.bits) (flag m w n s) = true := by
      rw [ok,h]; simp
    simp [no, answer, h]
  | some d =>
    rw [ite_eq_left ⟨hl,ok.mpr ⟨d,h⟩⟩, (result_spec b s).2 d h, answer_of_decode h]

theorem solve_encode {m w n : Nat} (x : Fin m → Bool) (d : Task m w n) (s : Nat) :
    solve m w n s (List.ofFn (encode x d).bits) = if Model.Named.count d.steps ≤ s then
      some (Model.Named.run (fun i => x (d.src i)) (d.steps.take d.time.val) d.wire) else none := by
  rw [solve_tape, answer_encode]

theorem reject_iff {m w n : Nat} (b : Data m w n) (s : Nat) :
    solve m w n s (List.ofFn b.bits) = none ↔ ¬ Ranges b ∨ s < charge b n := by
  rw [solve_tape, answer_none_iff]

private def test (t : Fin 4) : Task 2 3 3 where
  src i := if i = 0 then 0 else 1
  pair j := if j = 0 then (0,0) else if j = 1 then (0,1) else (2,1)
  time := t
  wire := 1

private def input (i : Fin 2) := decide (i = 0)

-- The self-pair is free; the two later comparisons consume different versions.
example : solve 2 3 3 2 (List.ofFn (encode input (test 1)).bits) = some false := by
  rw [solve_encode]; decide

example : solve 2 3 3 2 (List.ofFn (encode input (test 2)).bits) = some true := by
  rw [solve_encode]; decide

example : solve 2 3 3 1 (List.ofFn (encode input (test 2)).bits) = none := by
  rw [solve_encode]; decide

example : solve 0 0 0 0 (List.ofFn (show Data 0 0 0 from ⟨fun _ => false⟩).bits) = none := by
  rw [reject_iff]; decide

example : solve 2 3 3 2 [] = none := by
  rw [solve, ite_eq_right (by intro h; exact (by decide : ¬ [].length = tape 2 3 3) h.1)]

#print axioms solve_encode
#print axioms reject_iff

end CCV.NamedGraph
