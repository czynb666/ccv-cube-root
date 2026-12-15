import CCV.DraftCursor.FrontMatrix
import CCV.Sharing.Address

namespace CCV.DraftCursor.Front
open Picks Encoding

variable {m n : Nat} {r : Fin m → Ranking m} {x : Nat → Bool}

private theorem word_iff (hx : Reads n r x) (t j g : Fin m) :
    (∀ k, k < width m → Holds x (test (addr m n t.val j.val k) (g.val.testBit k))) ↔
      (r t).item j = g := by
  simp only [holds_test]
  constructor
  · intro h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < width m
    · exact (hx t j k hk).symm.trans (h k hk)
    have hcap : m + 2 < 2 ^ width m := Nat.lt_log2_self
    have hpow : m < 2 ^ k := Nat.lt_of_lt_of_le (by omega : m < 2 ^ width m)
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow (Nat.lt_trans ((r t).item j).isLt hpow),
      Nat.testBit_lt_two_pow (Nat.lt_trans g.isLt hpow)]
  · intro h k hk
    rw [hx t j k hk, h]

private def prev (t : Fin m) : Fin m := ⟨t.val - 1, by omega⟩

private theorem ports (r : Fin m → Ranking m) (t j g u : Fin m)
    (hu : (r (prev t)).item u = g) :
    leftPort m t.val j.val = leftIn t j ∧ rightPort m t.val g.val u.val = rightIn r t g := by
  have he : (r (prev t)).index g = u := by rw [← hu, Ranking.index_item]
  constructor
  · simp only [leftPort, leftIn, Nat.lt_one_iff]
  · simp only [← he, rightPort, Nat.lt_one_iff, rightIn]
    split <;> rfl

private theorem clause (hx : Reads n r x) (t j g u : Fin m) (b : Nat) :
    (∀ k, k < width m + width m + 2 → Holds x (cmpLit m n t.val j.val b g.val u.val k)) ↔
      (r t).item j = g ∧ (r (prev t)).item u = g ∧
      (encodeRow (.cmp (leftIn t j) (rightIn r t ((r t).item j)))).bit (fieldWidth m) b = true := by
  constructor
  · intro h
    have hg : (r t).item j = g := by
      apply (word_iff hx t j g).mp
      intro k hk
      simpa only [cmpLit, ite_eq_left hk] using h k (by omega)
    have hu : (r (prev t)).item u = g := by
      apply (word_iff hx (prev t) u g).mp
      intro k hk
      simpa only [cmpLit, ite_eq_right (show ¬width m + k < width m by omega),
        ite_eq_left (show width m + k < width m + width m by omega), Nat.add_sub_cancel_left, prev]
        using h (width m + k) (by omega)
    obtain ⟨hl, hr⟩ := ports r t j g u hu
    refine ⟨hg, hu, ?_⟩
    rw [hg]
    simpa only [cmpLit, ite_eq_right (show ¬width m + width m < width m by omega),
      ite_eq_right (Nat.lt_irrefl _), holds_const, hl, hr] using h (width m + width m) (by omega)
  · rintro ⟨hg, hu, hb⟩ k hk
    rw [cmpLit]
    split
    · exact (word_iff hx t j g).mpr hg k ‹_›
    split
    · exact (word_iff hx (prev t) u g).mpr hu (k - width m) (by omega)
    · obtain ⟨hl, hr⟩ := ports r t j g u hu
      rw [holds_const, hl, hr, ← hg]
      exact hb

private theorem cmp_iff (hx : Reads n r x) (t j : Fin m) (b : Nat) :
    (∃ a, a < m*m ∧ ∀ k, k < width m + width m + 2 →
      Holds x (cmpLit m n t.val j.val b (a/m) (a%m) k)) ↔
      (encodeRow (.cmp (leftIn t j) (rightIn r t ((r t).item j)))).bit (fieldWidth m) b = true := by
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨g, u, rfl⟩ := time_complete ha
    obtain ⟨hg, hu⟩ := Sharing.lane_unpack g.val u.isLt
    simp only [time, hg, hu] at h
    exact ((clause hx t j g u b).mp h).2.2
  · intro h
    let g := (r t).item j
    let u := (r (prev t)).index g
    refine ⟨time g u, Sharing.lane_bound g.isLt u.isLt, ?_⟩
    obtain ⟨hg, hu⟩ := Sharing.lane_unpack g.val u.isLt
    simp only [time, hg, hu]
    exact (clause hx t j g u b).mpr ⟨rfl, Ranking.item_index _ _, h⟩

private theorem const_iff (hm : 0 < m) (x : Nat → Bool) (b : Bool) :
    (∃ a, a < m*m ∧ ∀ k, k < width m + width m + 2 → Holds x b.toNat) ↔ b = true := by
  constructor
  · rintro ⟨_, _, h⟩
    exact (holds_const x b).mp (h 0 (by omega))
  · exact fun h => ⟨0, Nat.mul_pos hm hm, fun _ _ => (holds_const x b).mpr h⟩

/-- Only the finite ranking prefix matters, regardless of any appended archive. -/
theorem correct_of_agree {p : Nat} {y : Nat → Bool} (hn : 0 < n) (r : Fin m → Ranking m)
    (hy : Reads n r y) (heq : ∀ i, i < rankLen m n → x i = y i) (hp : p < descLen m + (m+m)) :
    Truth matrix m n x p ↔
      (if p < descLen m then codeInput (description r) p else inputs m (p - descLen m)) = true := by
  have hx : Reads n r x := by
    intro t j k hk
    have hi : addr m n t.val j.val k < rankLen m n :=
      Sharing.lane_bound (Sharing.lane_bound (Nat.mod_lt t.val hn) j.isLt) hk
    exact (heq _ hi).trans (hy t j k hk)
  have hm : 0 < m := by
    cases m with
    | zero => simp [descLen, rows] at hp
    | succ => omega
  by_cases hd : p < descLen m
  · rw [ite_eq_left hd, codeInput_encodeBits (description_eq r), encodeNet]
    let i := p / stride (fieldWidth m)
    have hi : i < rows m := (Nat.div_lt_iff_lt_mul (by unfold stride; omega)).mpr hd
    by_cases hl : i < m+m
    · rw [program_input r hl]
      dsimp only [i] at hl
      simp only [Truth, matrix, ite_eq_left hd, ite_eq_left hl, Option.getD_some]
      exact const_iff hm x _
    · unfold rows at hi
      obtain ⟨t, j, ht⟩ := time_complete (m := m) (d := i-(m+m)) (by omega)
      have he : (program r)[i]? = some (.cmp (leftIn t j) (rightIn r t ((r t).item j))) := by
        rw [show i = m+m+time t j by omega, program_lookup]
      rw [he]
      dsimp only [i] at hl ht
      obtain ⟨ht', hj⟩ := Sharing.lane_unpack t.val j.isLt
      simp only [Truth, matrix, ite_eq_left hd, ite_eq_right hl, ht, time, ht', hj, Option.getD_some]
      exact cmp_iff hx t j _
  · simp only [Truth, matrix, ite_eq_right hd]
    exact const_iff hm x _

/-- Exact checked program description followed by the input vector for `Picks.execute`. -/
theorem correct {p : Nat} (hn : 0 < n) (r : Fin m → Ranking m) (hx : Reads n r x)
    (hp : p < descLen m + (m+m)) :
    Truth matrix m n x p ↔
      (if p < descLen m then codeInput (description r) p else inputs m (p - descLen m)) = true :=
  correct_of_agree hn r hx (fun _ _ => rfl) hp

#print axioms matrix
#print axioms quote
#print axioms correct_of_agree
#print axioms correct

end CCV.DraftCursor.Front
