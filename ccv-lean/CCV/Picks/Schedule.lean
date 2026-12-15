import CCV.Picks.Base
import CCV.Model.Named

namespace CCV.Picks

open CCV.Model

variable {m : Nat}

def Ranking.item (r : Ranking m) (j : Fin m) : Fin m :=
  r.goods[j.val]'(by rw [r.length]; exact j.isLt)

def Ranking.index (r : Ranking m) (g : Fin m) : Fin m :=
  ⟨r.goods.idxOf g, by simpa only [r.length] using List.idxOf_lt_length_of_mem (r.all g)⟩

@[simp] theorem Ranking.item_index (r : Ranking m) (g : Fin m) : r.item (r.index g) = g :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem (r.all g))

@[simp] theorem Ranking.index_item (r : Ranking m) (j : Fin m) : r.index (r.item j) = j :=
  Fin.ext (r.nodup.idxOf_getElem j.val (by rw [r.length]; exact j.isLt))

theorem Ranking.split (r : Ranking m) (j : Fin m) :
    r.goods = r.goods.take j.val ++ r.item j :: r.goods.drop (j.val + 1) := by
  have h : j.val < r.goods.length := by rw [r.length]; exact j.isLt
  unfold item
  rw [List.getElem_cons_drop h, List.take_append_drop]

abbrev Edge (m : Nat) := Fin (m + m) × Fin (m + m)

/-- The first `k` full turns, using one new left wire per turn. -/
def sweep (r : Fin m → Ranking m) (k : Nat) : List (Edge m) :=
  ((List.finRange m).take k).flatMap (fun t => row t (r t).goods)

def schedule (r : Fin m → Ranking m) : List (Edge m) := sweep r m

def time (t j : Fin m) : Nat := t.val * m + j.val

theorem sweep_succ (r : Fin m → Ranking m) (t : Fin m) :
    sweep r (t.val + 1) = sweep r t.val ++ row t (r t).goods := by
  have h : t.val < (List.finRange m).length := by simp
  have he : (List.finRange m)[t.val] = t := by rw [List.getElem_finRange]; rfl
  simp [sweep, List.take_succ_eq_append_getElem h, he]

@[simp] theorem row_length (t : Fin m) (xs : List (Fin m)) : (row t xs).length = xs.length :=
  List.length_map _

private theorem count_append (xs ys : List (Edge m)) :
    Named.count (xs ++ ys) = Named.count xs + Named.count ys :=
  List.countP_append

@[simp] theorem row_count (t : Fin m) (xs : List (Fin m)) : Named.count (row t xs) = xs.length := by
  have h : Named.count (row t xs) = (row t xs).length := by
    apply List.countP_eq_length.mpr
    intro g hg
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
    simp
  exact h.trans (row_length _ _)

theorem sweep_stats (r : Fin m → Ranking m) (k : Nat) (hk : k ≤ m) :
    (sweep r k).length = k * m ∧ Named.count (sweep r k) = k * m := by
  induction k with
  | zero => simp [sweep, Named.count]
  | succ k ih =>
    let t : Fin m := ⟨k, hk⟩
    obtain ⟨hl, hc⟩ := ih (by omega)
    rw [sweep_succ r t, List.length_append, row_length, (r t).length, Nat.succ_mul]
    rw [count_append, row_count, (r t).length]
    exact ⟨congrArg (· + m) hl, congrArg (· + m) hc⟩

theorem schedule_stats (r : Fin m → Ranking m) :
    (schedule r).length = m * m ∧ Named.count (schedule r) = m * m :=
  sweep_stats r m (Nat.le_refl _)

theorem schedule_row (r : Fin m → Ranking m) (t : Fin m) :
    ∃ rest, schedule r = sweep r t.val ++ row t (r t).goods ++ rest := by
  refine ⟨((List.finRange m).drop (t.val + 1)).flatMap (fun u => row u (r u).goods), ?_⟩
  rw [← sweep_succ]
  unfold schedule sweep
  rw [← List.flatMap_append, List.take_append_drop, List.take_of_length_le (by simp)]

def beforeEdge (r : Fin m → Ranking m) (t j : Fin m) : List (Edge m) :=
  sweep r t.val ++ row t ((r t).goods.take j.val)

theorem before_stats (r : Fin m → Ranking m) (t j : Fin m) :
    (beforeEdge r t j).length = time t j ∧ Named.count (beforeEdge r t j) = time t j := by
  obtain ⟨hl, hc⟩ := sweep_stats r t.val (Nat.le_of_lt t.isLt)
  have h : ((r t).goods.take j.val).length = j.val := by
    rw [List.length_take, (r t).length, Nat.min_eq_left (Nat.le_of_lt j.isLt)]
  unfold beforeEdge time
  constructor
  · rw [List.length_append, hl, row_length, h]
  · rw [count_append, hc, row_count, h]

/-- Exact flat addressing of the comparison at column `j` of turn `t`. -/
theorem schedule_position (r : Fin m → Ranking m) (t j : Fin m) :
    (schedule r).take (time t j) = beforeEdge r t j ∧
    (schedule r)[time t j]? = some (left t, right ((r t).item j)) := by
  obtain ⟨rest, hs⟩ := schedule_row r t
  have hs' : schedule r = beforeEdge r t j ++ (left t, right ((r t).item j)) ::
      (row t ((r t).goods.drop (j.val + 1)) ++ rest) := by
    rw [hs]
    conv => lhs; arg 1; arg 2; arg 2; rw [(r t).split j]
    simp only [beforeEdge, row, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  rw [hs', ← (before_stats r t j).1, List.take_left, List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem schedule_after (r : Fin m → Ranking m) (t j : Fin m) :
    (schedule r).take (time t j + 1) = beforeEdge r t j ++ [(left t, right ((r t).item j))] := by
  rw [List.take_add_one, (schedule_position r t j).1, (schedule_position r t j).2]
  rfl

#print axioms schedule_stats
#print axioms schedule_position
#print axioms schedule_after

end CCV.Picks
