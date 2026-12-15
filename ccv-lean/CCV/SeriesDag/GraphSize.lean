import CCV.SeriesDag.Graph

namespace CCV.SeriesDag.Encoded
open Sharing RowLayout

theorem record_count (w n m : Nat) : n ≤ inputs w n m :=
  Nat.le_trans (Nat.le_mul_of_pos_right n (show 0 < Encoding.stride w by unfold Encoding.stride; omega))
    (Nat.le_add_right _ _)

theorem blocks_bound (s : Nat) : Capacity.blocks s ≤ s+1 := by
  apply Capacity.blocks_le.mpr
  have h := Nat.pow_le_pow_right (Nat.succ_pos s) (by decide : 1 ≤ 3)
  rw [Nat.pow_one] at h
  exact h

theorem finishN_poly {n c : Nat → Nat} (hn : Poly n) (hc : Poly c) :
    Poly (fun i => finishN (n i) (c i)) := by
  have hm := (Poly.const 11).mul hn
  have hh : Poly (fun i => BooleanValue.rounds (c i)) :=
    (Poly.const 4096).mul ((hc.add (Poly.const 1)).of_le (fun i => blocks_bound (c i)))
  have h1 := rounds_short hm
  have h2 := rounds_short h1.poly
  have hw := ((h2.add (Short.const 3)).add h1).slots
  exact (Dynamic.runN_poly hm hh).add (hn.twice.mul hw)

private theorem peak (f : Nat → Nat) (l : Nat) : ∃ i, i ≤ l ∧ ∀ j, j ≤ l → f j ≤ f i := by
  induction l with
  | zero => exact ⟨0,Nat.le_refl _, fun j hj => by rw [Nat.eq_zero_of_le_zero hj]; exact Nat.le_refl _⟩
  | succ l ih =>
    obtain ⟨i,hi,h⟩ := ih
    by_cases e : f i ≤ f (l+1)
    · refine ⟨l+1,Nat.le_refl _,?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact Nat.le_refl _
      · exact Nat.le_trans (h j (Nat.le_of_lt_succ hlt)) e
    · refine ⟨i,Nat.le_succ_of_le hi,?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact Nat.le_of_lt (Nat.lt_of_not_le e)
      · exact h j (Nat.le_of_lt_succ hlt)

/-- Maxima are used only to extract one exponent from a family bound.
    They do not affect a single gate of the graph. -/
private theorem envelope : ∃ k, ∀ l n c, n ≤ l → c ≤ l → finishN n c ≤ (l+2)^k := by
  let col := fun l i => (peak (finishN i) l).choose
  let row := fun l => (peak (fun i => finishN i (col l i)) l).choose
  have hr : Poly row := Poly.param.of_le fun l => (peak (fun i => finishN i (col l i)) l).choose_spec.1
  have hc : Poly (fun l => col l (row l)) :=
    Poly.param.of_le fun l => (peak (finishN (row l)) l).choose_spec.1
  obtain ⟨k,hk⟩ := finishN_poly hr hc
  refine ⟨k,fun l n c hn he => ?_⟩
  have h1 := (peak (finishN n) l).choose_spec.2 c he
  have h2 := (peak (fun i => finishN i (col l i)) l).choose_spec.2 n hn
  exact Nat.le_trans h1 (Nat.le_trans h2 (hk l))

theorem graph_polynomial : ∃ k, ∀ w n m cap,
    (graph w n m cap).size ≤ (inputs w n m + 2)^k := by
  obtain ⟨k,hk⟩ := envelope
  have hf : Poly (fun i => (i+2)^140) := ⟨140,fun _ => Nat.le_refl _⟩
  have hs : Poly (fun i => (i+2)^k) := ⟨k,fun _ => Nat.le_refl _⟩
  obtain ⟨e,he⟩ := hf.add hs
  refine ⟨e,fun w n m cap => ?_⟩
  have hn := record_count w n m
  have hc := Nat.le_trans (Nat.min_le_left n cap) hn
  rw [(graph_size w n m cap).2]
  exact Nat.le_trans (Nat.add_le_add (size_polynomial w n m cap) (hk _ _ _ hn hc)) (he _)

theorem graph_address_bits : ∃ k, ∀ w n m cap,
    (graph w n m cap).size ≤ 2^(k*Replay.sizeBits (inputs w n m)) := by
  obtain ⟨k,hk⟩ := graph_polynomial
  exact ⟨k,fun w n m cap => Nat.le_trans (hk w n m cap) (Replay.polynomial_fit _ _)⟩

#print axioms finishN_poly
#print axioms graph_polynomial
#print axioms graph_address_bits

end CCV.SeriesDag.Encoded
