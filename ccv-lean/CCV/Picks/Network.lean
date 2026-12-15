import CCV.Picks.Schedule
import CCV.Picks.Row

namespace CCV.Picks

open CCV.Model

variable {m : Nat} {r : Fin m → Ranking m} {pick : Fin m → Fin m}

def inputs (m i : Nat) : Bool := decide (i < m)

def initial (m : Nat) (i : Fin (m + m)) : Bool := inputs m i.val

@[simp] theorem initial_left (t : Fin m) : initial m (left t) = true := by
  simp [initial, inputs, left]

@[simp] theorem initial_right (g : Fin m) : initial m (right g) = false := by
  simp [initial, inputs, right, show ¬m + g.val < m by omega]

def boundary (r : Fin m → Ranking m) (k : Nat) : Fin (m + m) → Bool :=
  Named.run (initial m) (sweep r k)

def wires (r : Fin m → Ranking m) (d : Nat) : Fin (m + m) → Bool :=
  Named.run (initial m) ((schedule r).take d)

theorem wires_boundary (r : Fin m → Ranking m) (k : Nat) (hk : k ≤ m) :
    wires r (k * m) = boundary r k := by
  let rest := ((List.finRange m).drop k).flatMap (fun t => row t (r t).goods)
  have hs : schedule r = sweep r k ++ rest := by
    unfold schedule sweep rest
    rw [← List.flatMap_append, List.take_append_drop, List.take_of_length_le (by simp)]
  rw [wires, hs, ← (sweep_stats r k hk).1, List.take_left]
  rfl

theorem boundary_succ (r : Fin m → Ranking m) (t : Fin m) :
    boundary r (t.val + 1) = Named.run (boundary r t.val) (row t (r t).goods) := by
  simp only [boundary, sweep_succ, Named.run, List.foldl_append]

/-- Unprocessed turns still have their own token; the other side is exactly the
    set of goods assigned by the independent serial rule before the boundary. -/
theorem boundary_spec (hd : Draft r pick) (k : Nat) (hk : k ≤ m) :
    (∀ u, boundary r k (left u) = true ↔ k ≤ u.val) ∧
    (∀ g, boundary r k (right g) = true ↔ ∃ u : Fin m, u.val < k ∧ pick u = g) := by
  induction k with
  | zero =>
    have h : boundary r 0 = initial m := by simp [boundary, Named.run, sweep]
    simp [h]
  | succ k ih =>
    let t : Fin m := ⟨k, hk⟩
    obtain ⟨hl, hr⟩ := ih (by omega)
    have hlt : boundary r k (left t) = true := (hl t).mpr (Nat.le_refl _)
    obtain ⟨ht, hother, hg⟩ := row_state hlt (taken := Taken pick t) hr (hd t)
    rw [boundary_succ r t]
    constructor
    · intro u
      by_cases e : u = t
      · subst u
        rw [ht]
        simp [t]
      · rw [hother u e, hl u]
        have : u.val ≠ k := fun eq => e (Fin.ext eq)
        omega
    · intro g
      rw [hg g]
      constructor
      · rintro (⟨u, h, he⟩ | he)
        · exact ⟨u, Nat.lt_succ_of_lt h, he⟩
        · exact ⟨t, Nat.lt_succ_self k, he.symm⟩
      · rintro ⟨u, hu, he⟩
        by_cases h : u.val < k
        · exact .inl ⟨u, h, he⟩
        · have e : u = t := Fin.ext (by change u.val = k; omega)
          exact .inr (he.symm.trans (congrArg pick e))

theorem start_turn (hd : Draft r pick) (t : Fin m) :
    boundary r t.val (left t) = true ∧
    (∀ g, boundary r t.val (right g) = true ↔ Taken pick t g) := by
  obtain ⟨hl, hr⟩ := boundary_spec hd t.val (Nat.le_of_lt t.isLt)
  exact ⟨(hl t).mpr (Nat.le_refl _), hr⟩

theorem wires_before (r : Fin m → Ranking m) (t j : Fin m) :
    wires r (time t j) = Named.run (boundary r t.val) (row t ((r t).goods.take j.val)) := by
  simp only [wires, (schedule_position r t j).1, beforeEdge, boundary, Named.run, List.foldl_append]

theorem wires_step (r : Fin m → Ranking m) (t j : Fin m) :
    wires r (time t j + 1) =
      Named.step (wires r (time t j)) (left t, right ((r t).item j)) := by
  rw [wires, wires, schedule_after, (schedule_position r t j).1, Named.run_snoc]

/-- Inside the row the sole possible change is the transfer to the chosen good. -/
theorem wires_before_spec (hd : Draft r pick) (t j : Fin m) :
    wires r (time t j) = if pick t ∈ (r t).goods.take j.val then
      Named.step (boundary r t.val) (left t, right (pick t)) else boundary r t.val := by
  rw [wires_before]
  exact row_prefix_eq t (start_turn hd t).2 (hd t) ((r t).split j)

theorem hit_iff (hd : Draft r pick) (t j : Fin m) :
    (wires r (time t j) (left t) = true ∧
     wires r (time t j) (right ((r t).item j)) = false) ↔ (r t).item j = pick t := by
  obtain ⟨hl, hr⟩ := start_turn hd t
  rw [wires_before]
  exact row_hit_iff hl hr (hd t) ((r t).split j)

theorem transfer_iff (hd : Draft r pick) (t j : Fin m) :
    (wires r (time t j) (left t) = true ∧
     wires r (time t j) (right ((r t).item j)) = false ∧
     wires r (time t j + 1) (left t) = false ∧
     wires r (time t j + 1) (right ((r t).item j)) = true) ↔ (r t).item j = pick t := by
  obtain ⟨hl, hr⟩ := start_turn hd t
  rw [wires_step, wires_before]
  exact row_change_iff hl hr (hd t) ((r t).split j)

theorem unchanged_of_miss (hd : Draft r pick) (t j : Fin m) (hne : (r t).item j ≠ pick t) :
    wires r (time t j + 1) = wires r (time t j) := by
  rw [wires_step, wires_before]
  exact row_skip t (start_turn hd t).2 (hd t) ((r t).split j) hne

#print axioms boundary_spec
#print axioms wires_before_spec
#print axioms wires_step
#print axioms hit_iff
#print axioms transfer_iff
#print axioms unchanged_of_miss

end CCV.Picks
