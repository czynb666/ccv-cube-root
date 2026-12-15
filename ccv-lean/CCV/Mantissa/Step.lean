import CCV.Mantissa.Factor
import CCV.Mantissa.Norm
import CCV.Mantissa.Wires
import CCV.Mantissa.UpdateValue
import CCV.Mantissa.UpdateSpec

namespace CCV.Mantissa
open Words Sharing Defect

variable {B W j k n a c : Nat} {x t : Rat}

theorem Rep.quotient (h : Rep B j k n x) (ht : Factor a c t) :
    2^(B-1) ≤ 2*n*a/c ∧ 2*n*a/c < 2^(B+2) :=
  normQuot_bounds h.2.1 h.2.2.1 ht.pos (ht.eq ▸ ht.lo) (ht.eq ▸ ht.hi)

/-- Raising the exponent bias by one cancels the initial doubling of the
    dividend. Even exact powers of two use the upper of the adjacent bins. -/
theorem Rep.step (hB : 1 ≤ B) (h : Rep B j k n x) (ht : Factor a c t) :
    let p := updateVal B n a c k
    Rep B (j+1) p.2 p.1 (truncSig B (x*t)) := by
  let q := 2*n*a/c
  let r := updateShift B q
  obtain ⟨lo,hi⟩ := h.quotient ht
  obtain ⟨hl,hu⟩ := updateShift_window hB lo hi
  obtain ⟨hml,hmu⟩ := normShift_bounds hl hu
  refine ⟨(updateExp_fit h.1 B q).1,hml,hmu,?_⟩
  have e : ((k+r : Nat) : Int) - ((j+1 : Nat) : Int) = (k : Int) - j + r - 1 := by omega
  change truncSig B (x*t) = ((q/2^r : Nat) : Rat) *
    (sigPow (((k+r : Nat) : Int) - ((j+1 : Nat) : Int)) / (2 : Rat)^(B-1))
  rw [e]
  exact norm_truncSig hB ht.pos h.2.2.2 ht.eq hl hu

variable {v : Trace} {ρ : Env} {b d m : Nat} {r : Reg} {u z : Bus}

theorem step_spec (hB : 1 ≤ B) (hx : Register v ρ b d B j r x)
    (ha : Number v ρ b d W u a) (hc : Number v ρ b d W z c) (ht : Factor a c t) :
    Spec v b (updateB B W j r.1 u z r.2) (updateN B W j)
      (fun o => Register v ρ (b+updateN B W j) (d+updateD B W j) B (j+1) o (truncSig B (x*t))) := by
  obtain ⟨k,n,⟨nw,hn,en⟩,⟨kw,hk,ek⟩,hr⟩ := hx
  obtain ⟨aw,ha,ea⟩ := ha
  obtain ⟨cw,hc,ec⟩ := hc
  subst k n a c
  have hv := updateWords_val (j := j) (k := kw) (B := B) (n := nw) (a := aw) (b := cw)
    ρ ht.pos hr.1 (hr.quotient ht).2
  apply (updateB_spec (j := j) hn ha hc hk).map
  intro o ho
  exact ⟨_,_,⟨_,ho.1,hv.1⟩,⟨_,ho.2,hv.2⟩,hr.step hB ht⟩

/-- Run all updates in parallel. The denominator is a single shared power of two. -/
def advanceB (m B j : Nat) (s : Bank) (u : Lines) : Build Bank :=
  let w := factorWidth B m
  seqB (unitB w (Series.outputScale B m)) fun z =>
  parB m (updateN B w j) fun i => updateB B w j (s i).1 (u i) z (s i).2

def advanceN (m B j : Nat) :=
  unitN (factorWidth B m) + m * updateN B (factorWidth B m) j

def advanceD (m B j : Nat) := unitD + updateD B (factorWidth B m) j

variable {G : Net} {s : Bank} {U : Lines} {Y : Values}

theorem advance_spec (hg : Ordered G m) (hB : 1 ≤ B) (hu : tau B ≤ 1/32)
    (hs : State v ρ b d B j m s Y)
    (hn : Codes v ρ b d (factorWidth B m) m U
      (numerator G m B (Series.weightCodes B (weights G B Y)))) :
    Spec v b (advanceB m B j s U) (advanceN m B j)
      (fun o => State v ρ (b+advanceN m B j) (d+advanceD m B j) B (j+1) m o
        (advance G B (taylor G m B) Y)) := by
  let w := factorWidth B m
  dsimp only [advanceB, advanceN, advanceD, State]
  refine Spec.seq (unit_number (v := v) (ρ := ρ) (d := d)
    (show Series.outputScale B m < w from Nat.lt_succ_self _)) ?_
  intro z hz
  apply Spec.par (fun i a => Register v ρ (b+advanceN m B j) (d+advanceD m B j) B (j+1) a
    (advance G B (taylor G m B) Y i))
  intro i hi
  have inc := Nat.le_add_right (b+unitN w) (i*updateN B w j)
  have le := Nat.le_trans (Nat.le_add_right b (unitN w)) inc
  have hfac := (numerator_spec hg hs.positive hu hi).2.2.2
  apply (step_spec hB ((hs i hi).mono le (Nat.le_add_right d unitD))
    ((hn i hi).nat.mono le (Nat.le_add_right d unitD)) (hz.mono inc (Nat.le_refl _)) hfac).map
  intro a ha
  apply ha.mono _ (Nat.le_of_eq (Nat.add_assoc _ _ _))
  simpa only [advanceN, w, Nat.add_assoc] using end_lane hi (b+unitN w) (updateN B w j)

#print axioms Rep.step
#print axioms step_spec
#print axioms advance_spec

end CCV.Mantissa
