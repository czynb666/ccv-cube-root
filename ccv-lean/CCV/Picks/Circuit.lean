import CCV.Picks.Network
import CCV.Model.Semantics

namespace CCV.Picks

open CCV.Model

variable {m : Nat} {r : Fin m → Ranking m} {s : Store Bool} {pick : Fin m → Fin m}

/-- One load per wire; the assignment `inputs m` is independent of all rankings. -/
def program (r : Fin m → Ranking m) : List BGate :=
  Named.compile Fin.val (schedule r)

def slot (r : Fin m → Ranking m) (d : Nat) : Fin (m + m) → Nat :=
  Named.port ((schedule r).take d)

def comparison (r : Fin m → Ranking m) (t j : Fin m) : BGate :=
  .cmp (slot r (time t j) (left t)) (slot r (time t j) (right ((r t).item j)))

theorem program_stats (r : Fin m → Ranking m) :
    (program r).length = m + m + m * m ∧ (program r).countP BGate.isCmp = m * m := by
  simp only [program, Named.compile_length, Named.compile_count, (schedule_stats r).2, and_self]

theorem program_runs (r : Fin m → Ranking m) : ∃ s, bRun (inputs m) (program r) = some s := by
  obtain ⟨s, h, _⟩ := Named.simulate (inputs m) Fin.val (schedule r)
  exact ⟨s, h⟩

/-- This is syntactic non-reuse across *all* gate input occurrences. -/
theorem program_linear (r : Fin m → Ranking m) : ((program r).flatMap BGate.refs).Nodup := by
  obtain ⟨_, h⟩ := program_runs r
  exact (bRun_linear h).2.2.1

theorem program_split (r : Fin m → Ranking m) (t j : Fin m) :
    ∃ rest, program r = Named.compile Fin.val (beforeEdge r t j) ++ comparison r t j :: rest := by
  obtain ⟨rest, hs⟩ := Named.compile_prefix Fin.val
    ((schedule r).take (time t j + 1)) ((schedule r).drop (time t j + 1))
  rw [List.take_append_drop, schedule_after, Named.compile_snoc] at hs
  refine ⟨rest, ?_⟩
  simp [program, hs, comparison, slot, (schedule_position r t j).1, Named.emit]

theorem program_position (r : Fin m → Ranking m) (t j : Fin m) :
    (program r)[m + m + time t j]? = some (comparison r t j) := by
  obtain ⟨rest, hs⟩ := program_split r t j
  have hl : (Named.compile Fin.val (beforeEdge r t j)).length = m + m + time t j := by
    rw [Named.compile_length, (before_stats r t j).2]
  rw [hs, ← hl, List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem comparison_equation (hr : bRun (inputs m) (program r) = some s) (t j : Fin m) :
    let pos := m + m + time t j
    (∀ p ∈ (comparison r t j).refs, p < 2 * pos) ∧
    (comparison r t j).eval (inputs m) s.out = some (s.out (2 * pos), s.out (2 * pos + 1)) := by
  obtain ⟨rest, hs⟩ := program_split r t j
  rw [hs] at hr
  simpa only [Named.compile_length, (before_stats r t j).2] using bRun_equation hr

/-- Query an old version in the final archive; this consumes no extra port. -/
theorem read_slot (hr : bRun (inputs m) (program r) = some s) (d : Nat) (i : Fin (m + m)) :
    s.out (slot r d i) = some (wires r d i) :=
  Named.query (src := Fin.val) (cs := schedule r) hr d i

theorem output_slots (r : Fin m → Ranking m) (t j : Fin m) :
    let pos := m + m + time t j
    slot r (time t j + 1) (left t) = 2 * pos ∧
    slot r (time t j + 1) (right ((r t).item j)) = 2 * pos + 1 := by
  simp [slot, schedule_after, Named.port_snoc, (before_stats r t j).2]

theorem archive_transfer_iff (hr : bRun (inputs m) (program r) = some s) (hd : Draft r pick)
    (t j : Fin m) :
    let pos := m + m + time t j
    (s.out (slot r (time t j) (left t)) = some true ∧
     s.out (slot r (time t j) (right ((r t).item j))) = some false ∧
     s.out (2 * pos) = some false ∧ s.out (2 * pos + 1) = some true) ↔
      (r t).item j = pick t := by
  dsimp only
  rw [← (output_slots r t j).2, ← (output_slots r t j).1]
  simp only [read_slot hr, Option.some.injEq, transfer_iff hd]

/-- Test just the old pair `10` for the unique comparison of `t` with `g`. -/
def seen (r : Fin m → Ranking m) (s : Store Bool) (t g : Fin m) : Bool :=
  let d := time t ((r t).index g)
  (s.out (slot r d (left t)) == some true) && (s.out (slot r d (right g)) == some false)

theorem seen_iff (hr : bRun (inputs m) (program r) = some s) (hd : Draft r pick) (t g : Fin m) :
    seen r s t g = true ↔ g = pick t := by
  simpa only [seen, Bool.and_eq_true, beq_iff_eq, read_slot hr, Option.some.injEq,
    Ranking.item_index] using hit_iff hd t ((r t).index g)

def decode? (r : Fin m → Ranking m) (s : Store Bool) (t : Fin m) : Option (Fin m) :=
  (r t).goods.find? (seen r s t)

/-- Total also for unrelated stores. On a successful run the fallback is unreachable. -/
def decode (r : Fin m → Ranking m) (s : Store Bool) (t : Fin m) : Fin m :=
  (decode? r s t).getD t

theorem decode?_eq_some (hr : bRun (inputs m) (program r) = some s) (hd : Draft r pick)
    (t : Fin m) : decode? r s t = some (pick t) := by
  unfold decode?
  cases he : (r t).goods.find? (seen r s t) with
  | none =>
    exact False.elim (List.find?_eq_none.mp he _ ((r t).all (pick t))
      ((seen_iff hr hd t _).mpr rfl))
  | some g => exact congrArg some ((seen_iff hr hd t g).mp (List.find?_some he))

theorem decode_eq (hr : bRun (inputs m) (program r) = some s) (hd : Draft r pick) :
    decode r s = pick := by
  funext t
  rw [decode, decode?_eq_some hr hd]
  rfl

#print axioms program_stats
#print axioms program_runs
#print axioms program_linear
#print axioms program_position
#print axioms comparison_equation
#print axioms read_slot
#print axioms archive_transfer_iff
#print axioms seen_iff
#print axioms decode_eq

end CCV.Picks
