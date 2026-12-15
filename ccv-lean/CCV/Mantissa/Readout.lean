import CCV.Mantissa.Aligned
import CCV.Sharing.ArithSigned

namespace CCV.Mantissa
open Words Words.Bits Sharing

/-- One threshold, shared by every comparison. Equality returns false. -/
def testB (m B j : Nat) (s : Bank) : Build Bus :=
  let w := alignWidth B j
  seqB (shiftBankB m B j s) fun u =>
  seqB (unitB w (B-1+j)) fun t =>
  parB m (ultN (rounds w) w) fun i => ultB (rounds w) w t (u i)

def testN (m B j : Nat) :=
  let w := alignWidth B j
  m * alignN B j + (unitN w + m * ultN (rounds w) w)

def testD (B j : Nat) := alignD j + ultD (rounds (alignWidth B j))

def Answers (v : Trace) (b d m : Nat) (r : Bus) (y : Defect.Values) : Prop :=
  ∀ i, i < m → r i < b ∧ v.dep (r i) ≤ d ∧ v.val (r i) = decide (1 < y i)

variable {v : Trace} {ρ : Env} {b d B j m n : Nat} {x : Rat} {s : Bank} {y : Defect.Values}

theorem threshold_eq (e : x * (2 : Rat)^(B-1+j) = (n : Rat)) :
    decide (2^(B-1+j) < n) = decide (1 < x) := by
  have h : 2^(B-1+j) < n ↔ 1 < x := by
    rw [← Rat.natCast_lt_natCast, Rat.natCast_pow, Rat.natCast_ofNat, ← e]
    have h := Rat.mul_lt_mul_right (a := 1) (b := x)
      (Rat.pow_pos (n := B-1+j) (by decide : (0 : Rat) < 2))
    rwa [Rat.one_mul] at h
  simp only [h]

private theorem compare_spec {t u : Bus}
    (ht : Number v ρ b d (alignWidth B j) t (2^(B-1+j))) (hu : Aligned v ρ b d B j u x) :
    let w := alignWidth B j
    Spec v b (ultB (rounds w) w t u) (ultN (rounds w) w)
      (fun a => a < b+ultN (rounds w) w ∧ v.dep a ≤ d+ultD (rounds w) ∧
        v.val a = decide (1 < x)) := by
  let w := alignWidth B j
  obtain ⟨tw,ht,et⟩ := ht
  obtain ⟨_,⟨nw,hn,en⟩,_,e⟩ := hu
  have room : w ≤ 2^rounds w := Nat.le_of_lt Nat.lt_log2_self
  apply (ultB_spec (rounds w) ht hn).map
  intro a ha
  have he := ha.eval.trans (eval_ult ρ room tw nw)
  rw [et, en, threshold_eq e] at he
  exact ⟨ha.lt, ha.depth, he⟩

theorem test_spec (hB : 1 ≤ B) (h : State v ρ b d B j m s y) :
    Spec v b (testB m B j s) (testN m B j)
      (fun r => Answers v (b+testN m B j) (d+testD B j) m r y) := by
  let w := alignWidth B j
  have lt : B-1+j < w := by unfold w alignWidth; omega
  dsimp only [testB, testN, testD, Answers]
  refine Spec.seq h.shiftBank_spec ?_
  intro u hu
  refine Spec.seq (unit_number (v := v) (ρ := ρ) (d := d) lt) ?_
  intro t ht
  apply Spec.par (fun i a => a < b+testN m B j ∧ v.dep a ≤ d+testD B j ∧
    v.val a = decide (1 < y i))
  intro i hi
  have hl : unitD ≤ alignD j := Nat.le_add_right _ _
  have inc := Nat.le_add_right (b+m*alignN B j+unitN w) (i*ultN (rounds w) w)
  apply (compare_spec (ht.mono inc (Nat.add_le_add_left hl _))
    ((hu i hi).mono (Nat.le_trans (Nat.le_add_right _ _) inc) (Nat.le_refl _))).map
  rintro a ⟨ha,hd,he⟩
  have le := end_lane hi (b+m*alignN B j+unitN w) (ultN (rounds w) w)
  refine ⟨Nat.lt_of_lt_of_le ha ?_, Nat.le_trans hd ?_, he⟩
  · change _ ≤ b+(m*alignN B j + (unitN w + m*ultN (rounds w) w))
    simpa only [Nat.add_assoc] using le
  · exact Nat.le_of_eq (Nat.add_assoc _ _ _)

#print axioms threshold_eq
#print axioms test_spec

end CCV.Mantissa
