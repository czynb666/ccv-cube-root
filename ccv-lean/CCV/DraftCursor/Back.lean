import CCV.DraftCursor.Base
import CCV.Sharing.Address

namespace CCV.DraftCursor.Back
open Picks IndexExpr Registers

private def oldLeft (m t j : Nat) :=
  if j < 1 then 2 * t else 2 * (m + m + (t * m + (j - 1)))

private def newLeft (m t j : Nat) := 2 * (m + m + (t * m + j))

private def column (m n t j g k : Nat) : Nat :=
  if k < width m then test (addr m n t j k) (g.testBit k)
  else if k < width m + 1 then test (rankLen m n + oldLeft m t j) true
  else if k < width m + 2 then test (rankLen m n + newLeft m t j) false
  else 1

/-- Output `p` names an agent and a good; witness `a` names a comparison.
    Only the owner of its turn can use the comparison's left-wire transition. -/
def matrix : Matrix := fun m n p a k =>
  if a / m % n = p / m then column m n (a / m) (a % m) (p % m) k else 0

variable {v : Nat}

private def columnCode (m n t j g k : Expr v) : Expr v :=
  let w := (m + 2).log + 1
  let base := n * m * w
  let pos := (t % n * m + j) * w + k
  let old := Expr.iteLt j 1 (2 * t) (2 * (m + m + (t * m + (j - 1))))
  let new := 2 * (m + m + (t * m + j))
  .iteLt k w (2 + 2 * pos + TreeCursor.Twig.digit g k)
    (.iteLt k (w + 1) (2 + 2 * (base + old) + 1)
      (.iteLt k (w + 2) (2 + 2 * (base + new)) 1))

private theorem eval_columnCode (m n t j g k : Expr v) (z : Nat) (s : Bank v) :
    (columnCode m n t j g k).eval z s = column (m.eval z s) (n.eval z s) (t.eval z s)
      (j.eval z s) (g.eval z s) (k.eval z s) := by
  change (if k.eval z s < width (m.eval z s) then
    2 + 2 * addr (m.eval z s) (n.eval z s) (t.eval z s) (j.eval z s) (k.eval z s) +
      (TreeCursor.Twig.digit g k).eval z s else _) = _
  rw [TreeCursor.Twig.eval_digit, MuxCursor.Bit.digit_testBit]
  rfl

private theorem eval_guard (u i l : Expr v) (z : Nat) (s : Bank v) :
    (Expr.iteLt u i 0 (.iteLt i u 0 l)).eval z s =
      if u.eval z s = i.eval z s then l.eval z s else 0 := by
  change (if u.eval z s < i.eval z s then 0
    else if i.eval z s < u.eval z s then 0 else l.eval z s) = _
  by_cases h : u.eval z s = i.eval z s
  · simp [h]
  · rcases Nat.lt_or_gt_of_ne h with lt | gt
    · simp [h, lt]
    · simp [h, gt]

def quote : Quote matrix where
  code m n p a k :=
    let u := a / m % n
    let i := p / m
    .iteLt u i 0 (.iteLt i u 0 (columnCode m n (a / m) (a % m) (p % m) k))
  spec m n p a k z s := by
    rw [eval_guard, eval_columnCode]
    rfl

variable {m n : Nat} {x : Nat → Bool} {r : Fin m → Ranking m}

private theorem read_item (hx : Reads n r x) (t j g : Fin m) :
    (∀ k, k < width m → x (addr m n t.val j.val k) = g.val.testBit k) ↔ (r t).item j = g := by
  constructor
  · intro hb
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < width m
    · exact (hx t j k hk).symm.trans (hb k hk)
    · have cap : m < 2 ^ width m :=
        Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 2)) Nat.lt_log2_self
      have h : m < 2 ^ k := Nat.lt_of_lt_of_le cap
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk))
      rw [Nat.testBit_lt_two_pow (Nat.lt_trans ((r t).item j).isLt h),
        Nat.testBit_lt_two_pow (Nat.lt_trans g.isLt h)]
  · rintro rfl
    exact hx t j

private theorem archived (ha : Archive n r x) (d : Nat) (t : Fin m) :
    x (rankLen m n + slot r d (left t)) = wires r d (left t) := by
  have h := read_slot (execute_eq r) d (left t)
  obtain ⟨ht, _, _, valid⟩ := Model.bRun_linear (execute_eq r)
  have hb := valid.bound _ _ h
  rw [ht, (program_stats r).1] at hb
  rw [ha _ hb, h]
  rfl

/-- The old and new versions of the left wire suffice: a miss changes neither wire. -/
private theorem falls_iff (ha : Archive n r x) (t j : Fin m) :
    (x (rankLen m n + oldLeft m t.val j.val) = true ∧
     x (rankLen m n + newLeft m t.val j.val) = false) ↔ (r t).item j = picks r t := by
  have h₀ : oldLeft m t.val j.val = slot r (time t j) (left t) := by
    simp only [slot_left, oldLeft, leftIn, Nat.lt_one_iff]
  have h₁ : newLeft m t.val j.val = slot r (time t j + 1) (left t) := (output_slots r t j).1.symm
  rw [h₀, h₁, archived ha, archived ha]
  constructor
  · rintro ⟨hi, ho⟩
    apply Decidable.byContradiction
    intro hne
    rw [unchanged_of_miss (picks_spec r) t j hne, hi] at ho
    contradiction
  · intro he
    obtain ⟨hi, _, ho, _⟩ := (transfer_iff (picks_spec r) t j).mpr he
    exact ⟨hi, ho⟩

private theorem column_iff (hx : Reads n r x) (ha : Archive n r x) (t j g : Fin m) :
    (∀ k, k < width m + width m + 2 → Holds x (column m n t.val j.val g.val k)) ↔
      (r t).item j = g ∧ (r t).item j = picks r t := by
  rw [← read_item hx t j g, ← falls_iff ha t j]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_, ?_⟩
    · simpa only [column, ite_eq_left hk, holds_test] using h k (by omega)
    · simpa [column] using h (width m) (by omega)
    · simpa [column, show ¬width m + 1 < width m by omega] using h (width m + 1) (by omega)
  · rintro ⟨hb, hi, ho⟩ k _
    unfold column
    split
    · exact (holds_test ..).mpr (hb k ‹_›)
    split
    · exact (holds_test ..).mpr hi
    split
    · exact (holds_test ..).mpr ho
    · simp [Holds]

private theorem term_iff (hx : Reads n r x) (ha : Archive n r x) (i : Fin n) (g t j : Fin m) :
    (∀ k, k < width m + width m + 2 → Holds x (matrix m n (i.val*m + g.val) (time t j) k)) ↔
      t.val % n = i.val ∧ (r t).item j = g ∧ (r t).item j = picks r t := by
  obtain ⟨hi, hg⟩ := Sharing.lane_unpack i.val g.isLt
  obtain ⟨ht, hj⟩ := Sharing.lane_unpack t.val j.isLt
  simp only [matrix, time, hi, hg, ht, hj]
  by_cases h : t.val % n = i.val
  · simpa only [h, ite_true, true_and] using column_iff hx ha t j g
  · constructor
    · intro hall
      have hzero := hall 0 (by omega)
      simp [h, Holds] at hzero
    · exact fun he => False.elim (h he.1)

theorem correct (hn : 0 < n) (r : Fin m → Ranking m) (hx : Reads n r x) (ha : Archive n r x)
    (i : Fin n) (g : Fin m) :
    Truth matrix m n x (i.val*m + g.val) ↔ g ∈ allocation n r i.val := by
  rw [allocation_mem hn]
  constructor
  · rintro ⟨a, hlt, hall⟩
    obtain ⟨t, j, rfl⟩ := time_complete hlt
    obtain ⟨hi, hg, hp⟩ := (term_iff hx ha i g t j).mp hall
    exact ⟨t, hi, (observed r t g).mpr (hg.symm.trans hp)⟩
  · rintro ⟨t, hi, hs⟩
    let j := (r t).index g
    have hg : (r t).item j = g := (r t).item_index g
    exact ⟨time t j, Sharing.lane_bound t.isLt j.isLt,
      (term_iff hx ha i g t j).mpr ⟨hi, hg, hg.trans ((observed r t g).mp hs)⟩⟩

#print axioms quote
#print axioms correct

end CCV.DraftCursor.Back
