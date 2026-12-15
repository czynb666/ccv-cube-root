import CCV.MixedTail.Defs

namespace CCV.MixedTail
open Sharing SeriesDag MixedSeries MixedDag MixedClear
open Series (IVec isum)

@[simp] theorem dotB_size (m L b p w : Nat) (z old : Lines) (lo j : Nat) (c : Lines) (s : Nat) :
    (dotB m L b p w z old lo j c s).size = zdotN (temp m L b p w) (L+1) :=
  sDotWordB_size ..

variable {v : Trace} {ρ : Env} {s D m L b p w d lo j : Nat} {a : Bus}
  {zs os c : Lines} {z old : IVec}

/-- The empty word uses `lo` at every position, including its sign. -/
private theorem extend_input {u W h : Nat} {r : Bus} {x : Int}
    (hr : Z v ρ s D u r x) (hl : Bit v ρ s D lo (.lit false)) (hw : u ≤ W) (hu : u ≤ h+1) :
    Z v ρ s D W (signWire u lo r) x ∧ x.natAbs ≤ 2^h := by
  obtain ⟨f,hf,rfl⟩ := hr
  refine ⟨⟨Words.signPad u f, ?_, Words.sval_signPad ρ hw f⟩, ?_⟩
  · intro i _
    unfold signWire Words.signPad
    split
    · exact hl
    · exact hf _ (by omega)
  · have ht := Words.sval_fits ρ (h+1) (Words.signPad u f)
    rw [Words.fitsSigned_succ, Words.sval_signPad ρ hu] at ht
    omega

private theorem coeff_bound (hd : U v ρ s D (width (L*m) b) a d) (p j t : Nat) :
    coeff m L d p j t ≤ 2^scaleBits m L b p := by
  have hu : d ≤ 2^width (L*m) b := by
    obtain ⟨f,_,rfl⟩ := hd
    exact Nat.le_of_lt (Words.val_lt ρ _ f)
  have hp {k : Nat} (hk : k ≤ 2*(L*m)) : d^k ≤ 2^(width (L*m) b * (2*(L*m))) := by
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left hu k) (Nat.pow_le_pow_right (Nat.two_pow_pos _) hk)
  rw [coeff, scaleBits, Nat.pow_add, Nat.pow_add, Nat.pow_mul 2 3]
  split
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 8)
      (Nat.sub_le L (t+1)))) (hp (Nat.sub_le _ _))
  · exact Nat.mul_le_mul (Nat.le_mul_of_pos_left (8^L) (Nat.two_pow_pos p)) (hp (Nat.le_refl _))

private def dataAt (m L j : Nat) (z old : IVec) : IVec := fun t =>
  if t < L then z (t*m+j) else old j

private theorem dot_restore (m L d p j : Nat) (z old : IVec) :
    isum (L+1) (fun t => dataAt m L j z old t * (coeff m L d p j t : Int)) =
      (restore m L d (2^p) z j (old j)).num := by
  rw [isum, Int.add_comm]
  simp only [restore, dataAt, coeff, Nat.lt_irrefl, ite_false]
  apply congrArg (old j * (base m L d : Int) + ·)
  apply isum_congr
  intro t ht
  simp only [ite_eq_left ht]

theorem dotB_spec (hj : j < m) (hd : U v ρ s D (width (L*m) b) a d)
    (hz : ZVec v ρ s D (width (L*m) b) (L*m) zs z) (ho : ZVec v ρ s D w m os old)
    (hl : Bit v ρ s D lo (.lit false))
    (hc : ∀ t, t < L+1 → Z v ρ s D (temp m L b p w) (c t) (coeff m L d p j t : Int)) :
    Spec v s (dotB m L b p w zs os lo j c) (zdotN (temp m L b p w) (L+1)) (fun r =>
      Z v ρ (s+zdotN (temp m L b p w) (L+1)) (D+zdotD (temp m L b p w) (L+1))
        (temp m L b p w) r (restore m L d (2^p) z j (old j)).num) := by
  let W := temp m L b p w
  let h := w + width (L*m) b - 1
  have hpos : 0 < width (L*m) b := Nat.succ_pos _
  have hw : w + width (L*m) b ≤ W := by unfold W temp; omega
  have hx (t : Nat) : Z v ρ s D W (inputs m L b w zs os lo j t) (dataAt m L j z old t) ∧
      (dataAt m L j z old t).natAbs ≤ 2^h := by
    unfold inputs dataAt
    split
    next ht => exact extend_input (hz _ (flat_lt hj ht)) hl (by omega) (by unfold h; omega)
    next => exact extend_input (ho j hj) hl (by omega) (by unfold h; omega)
  have ha : SmallVec (L+1) h (dataAt m L j z old) := fun t _ => (hx t).2
  have hb : SmallVec (L+1) (scaleBits m L b p) (fun t => (coeff m L d p j t : Int)) := by
    intro t _
    rw [Int.natAbs_natCast]
    exact coeff_bound hd p j t
  have hfit := (ha.mul hb).sumFits (W := W) (by unfold W temp h; omega)
  rw [← dot_restore]
  exact zdot_spec (show 0 < W by omega) (fun t _ => (hx t).1) hc hfit.total

#print axioms dotB_size
#print axioms dotB_spec

end CCV.MixedTail
