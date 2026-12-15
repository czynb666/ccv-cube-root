import CCV.Picks.Circuit

namespace CCV.Picks

open CCV.Model

variable {m : Nat}

/-- The left predecessor is the previous column of this row, or its input. -/
def leftIn (t j : Fin m) : Nat :=
  if j.val = 0 then 2 * t.val else 2 * (m + m + (t.val * m + (j.val - 1)))

/-- The right predecessor is at the same good in the previous row, or its input. -/
def rightIn (r : Fin m → Ranking m) (t g : Fin m) : Nat :=
  if h : t.val = 0 then 2 * (m + g.val) else
    let u : Fin m := ⟨t.val - 1, by omega⟩
    2 * (m + m + time u ((r u).index g)) + 1

private theorem fresh_left (r : Fin m → Ranking m) (t : Fin m) (k : Nat) (hk : k ≤ t.val) :
    Named.port (sweep r k) (left t) = 2 * t.val := by
  induction k with
  | zero => simp [sweep, left]
  | succ k ih =>
    let u : Fin m := ⟨k, by omega⟩
    have ne : t ≠ u := by intro e; have := congrArg Fin.val e; simp [u] at this; omega
    rw [sweep_succ r u, Named.port_unchanged]
    · exact ih (by omega)
    · intro e he
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
      simp [Named.Writes, ne]

theorem slot_left (r : Fin m → Ranking m) (t j : Fin m) :
    slot r (time t j) (left t) = leftIn t j := by
  unfold leftIn
  split
  · rename_i hz
    rw [slot, (schedule_position r t j).1, beforeEdge, hz]
    simpa [row] using fresh_left r t t.val (Nat.le_refl _)
  · rename_i hn
    let i : Fin m := ⟨j.val - 1, by omega⟩
    have ht : time t j = time t i + 1 := by simp only [time, i]; omega
    rw [ht]
    exact (output_slots r t i).1

private theorem cut_good (s : Ranking m) (g : Fin m) :
    let j := s.index g
    let xs := s.goods.take j.val
    let ys := s.goods.drop (j.val + 1)
    s.goods = xs ++ g :: ys ∧ g ∉ xs ∧ g ∉ ys := by
  have hs := s.split (s.index g)
  rw [Ranking.item_index] at hs
  have hn := s.nodup
  rw [hs, List.nodup_append] at hn
  exact ⟨hs, fun hg => hn.2.2 g hg g (by simp) rfl, (List.nodup_cons.mp hn.2.1).1⟩

private theorem skip_right (xs : List (Edge m)) (u g : Fin m) (as : List (Fin m))
    (ha : g ∉ as) : Named.port (xs ++ row u as) (right g) = Named.port xs (right g) := by
  apply Named.port_unchanged
  intro e he
  obtain ⟨a, hm, rfl⟩ := List.mem_map.mp he
  have ne : g ≠ a := by intro h; exact ha (h ▸ hm)
  simp [Named.Writes, ne]

private theorem last_right (r : Fin m → Ranking m) (u g : Fin m) :
    Named.port (sweep r (u.val + 1)) (right g) = 2 * (m + m + time u ((r u).index g)) + 1 := by
  let j := (r u).index g
  obtain ⟨hs, _, hn⟩ := cut_good (r u) g
  have he : sweep r (u.val + 1) = beforeEdge r u j ++ [(left u, right g)] ++
      row u ((r u).goods.drop (j.val + 1)) := by
    rw [sweep_succ]
    conv => lhs; rw [hs]
    simp only [beforeEdge, row, j, List.map_append, List.map_cons, List.append_assoc,
      List.cons_append, List.nil_append]
  rw [he, skip_right _ _ _ _ hn, Named.port_snoc]
  simp [(before_stats r u j).2, j]

theorem slot_right (r : Fin m → Ranking m) (t g : Fin m) :
    slot r (time t ((r t).index g)) (right g) = rightIn r t g := by
  rw [slot, (schedule_position r t _).1, beforeEdge, skip_right _ _ _ _ (cut_good (r t) g).2.1]
  unfold rightIn
  split
  · rename_i hz
    rw [hz]
    simp [sweep, right]
  · rename_i hn
    let u : Fin m := ⟨t.val - 1, by omega⟩
    have hu : t.val = u.val + 1 := by simp only [u]; omega
    exact (congrArg (fun k => Named.port (sweep r k) (right g)) hu).trans (last_right r u g)

/-- The actual gate can be addressed without tracing the compiled prefix. -/
theorem program_lookup (r : Fin m → Ranking m) (t j : Fin m) :
    (program r)[m + m + time t j]? = some (.cmp (leftIn t j) (rightIn r t ((r t).item j))) := by
  have h := slot_right r t ((r t).item j)
  rw [Ranking.index_item] at h
  rw [program_position, comparison, slot_left, h]

theorem seen_lookup (r : Fin m → Ranking m) (s : Store Bool) (t g : Fin m) :
    seen r s t g = true ↔
      s.out (leftIn t ((r t).index g)) = some true ∧ s.out (rightIn r t g) = some false := by
  simp only [seen, slot_left, slot_right, Bool.and_eq_true, beq_iff_eq]

#print axioms program_lookup
#print axioms seen_lookup

end CCV.Picks
