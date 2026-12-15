import CCV.MixedClear.Budget
import CCV.MixedClear.Build
import CCV.MixedClear.Tape

namespace CCV.MixedClear
open Sharing Series MixedBridge

variable {p q : Nat → Nat}

theorem inputN_poly (hp : Poly p) (hq : Poly q) : Poly (fun i => inputN (p i) (q i)) :=
  (((hp.add (hp.mul hp)).add ((hp.mul hp).mul hp)).mul (Poly.const 2)).mul (hq.add (Poly.const 2))

theorem commonN_poly (hp : Poly p) (hq : Poly q) : Poly (fun i => commonN (p i) (q i)) := by
  have hn := hp.add (Poly.const 1)
  have hc := prodN_poly (width_poly hp hq) (SeriesDag.rounds_short hn)
  exact (hp.mul ((hn.mul hc).add hc)).add hc

theorem laneN_poly (hp : Poly p) (hq : Poly q) : Poly (fun i => laneN (p i) (q i)) := by
  have hw := width_poly hp hq
  have ht := SeriesDag.rounds_short (hp.twice.add (Poly.const 2))
  exact hw.resized.add (hw.division.add ((prodN_poly hw ht).add (signedN_poly hw)))

theorem clearN_poly (hp : Poly p) (hq : Poly q) : Poly (fun i => clearN (p i) (q i)) := by
  have u := hp.mul (laneN_poly hp hq)
  have a := hp.mul u
  exact (commonN_poly hp hq).add (u.add (a.add (hp.mul a)))

theorem runN_poly (hp : Poly p) (hq : Poly q) : Poly (fun i => runN (p i) (q i)) :=
  (clearN_poly hp hq).add (MixedDag.solveN_poly hp (bits_poly hp hq))

private theorem peak (f : Nat → Nat) (l : Nat) : ∃ i, i ≤ l ∧ ∀ j, j ≤ l → f j ≤ f i := by
  induction l with
  | zero => exact ⟨0, Nat.le_refl _, fun j hj => by rw [Nat.eq_zero_of_le_zero hj]; exact Nat.le_refl _⟩
  | succ l ih =>
    obtain ⟨i,hi,h⟩ := ih
    rcases Nat.le_total (f i) (f (l+1)) with h' | h'
    · refine ⟨l+1,Nat.le_refl _, fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact Nat.le_refl _
      · exact Nat.le_trans (h j (Nat.le_of_lt_succ hlt)) h'
    · refine ⟨i,Nat.le_succ_of_le hi,fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact h'
      · exact h j (Nat.le_of_lt_succ hlt)

/-- The finite maximum only selects the worst shape for the proof.
    The program, its addresses and its exact gate count do not use it. -/
theorem gate_polynomial : ∃ k, ∀ n b, inputN n b + runN n b ≤ (n+b+2)^k := by
  let cost := fun s i => inputN i (s-i) + runN i (s-i)
  let pick := fun s => (peak (cost s) s).choose
  have hn : Poly pick := Poly.param.of_le (fun s => (peak (cost s) s).choose_spec.1)
  have hb := Poly.param.sub pick
  obtain ⟨k,hk⟩ := (inputN_poly hn hb).add (runN_poly hn hb)
  refine ⟨k,fun n b => ?_⟩
  have h := (peak (cost (n+b)) (n+b)).choose_spec.2 n (Nat.le_add_right _ _)
  simpa only [cost, Nat.add_sub_cancel_left] using Nat.le_trans h (hk (n+b))

theorem clearD_bound (n b : Nat) : clearD n b ≤ 617 * levels n b ^ 3 := by
  have hw := width_ge n b
  have h1 := prodD_bound (levels_cover (n := n) (b := b) (show n+1 ≤ 2*width n b by omega))
  have h2 := prodD_bound (levels_cover (n := n) (b := b) (show 2*n+2 ≤ 2*width n b by omega))
  have h3 := divideD_bound n b
  have h4 := timesD_bound n b
  have hp := levels_pos n b
  have h5 : 0 < levels n b ^ 3 := Nat.pow_pos hp
  have h6 := Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)
  dsimp only [clearD, commonD, laneD, lowD]
  unfold levels at *
  omega

theorem runD_bound (n b : Nat) : runD n b ≤ 1788 * levels n b ^ 4 := by
  have h := solveD_bound n b
  have := clearD_bound n b
  have := Nat.pow_le_pow_right (levels_pos n b) (by decide : 3 ≤ 4)
  unfold MixedDag.depthConst at h
  unfold runD
  omega

def clearConst : Nat := 617 * 11^3
def runConst : Nat := 1788 * 11^4

theorem clearD_log3 (n b : Nat) : clearD n b ≤ clearConst * rounds (n+b+2)^3 := by
  apply Nat.le_trans (clearD_bound _ _)
  rw [clearConst, Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (levels_log n b) _)

theorem runD_log4 (n b : Nat) : runD n b ≤ runConst * rounds (n+b+2)^4 := by
  apply Nat.le_trans (runD_bound _ _)
  rw [runConst, Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (levels_log n b) _)

theorem family_depth (hp : Poly p) (hq : Poly q) :
    ∃ c, ∀ i, runD (p i) (q i) ≤ c * Replay.sizeBits i ^ 4 := by
  obtain ⟨k,hk⟩ := (SeriesDag.rounds_short ((hp.add hq).add (Poly.const 2))).bits
  refine ⟨runConst*k^4, fun i => Nat.le_trans (runD_log4 _ _) ?_⟩
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hk i) _)

#print axioms clearN_poly
#print axioms runN_poly
#print axioms gate_polynomial
#print axioms clearD_log3
#print axioms runD_log4
#print axioms family_depth

end CCV.MixedClear
