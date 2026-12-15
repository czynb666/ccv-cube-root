import CCV.Mantissa.Aligned
import CCV.Mantissa.Factor
import CCV.Mantissa.Theta

namespace CCV.Mantissa
open Words Sharing Defect

/-- Only the average rows need the half-weight hypothesis. -/
def Half (G : Net) (m : Nat) : Prop :=
  ∀ i, i < m → ∀ a c p, G i = .avg a c p → p = 1/2

def weightLaneB (w B i : Nat) (u : Lines) (z : Bus) : Defect.Gate → Build Bus
  | .avg a c _ => thetaB w B (u a) (u c)
  | _ => seqB (thetaB w B (u i) (u i)) fun _ => pureB z

/-- The row schedule depends on the shape alone. Non-averages run a valid
    dummy division for equal lane sizes but expose the shared zero bus. -/
def weightsB (G : Net) (m B j : Nat) (s : Bank) : Build Lines :=
  seqB (shiftBankB m B j s) fun u =>
  seqB (zeroB B) fun z =>
  parB m (thetaN (alignWidth B j) B) fun i => weightLaneB (alignWidth B j) B i u z (G i)

def weightsN (m B j : Nat) :=
  m * alignN B j + (zeroN B + m * thetaN (alignWidth B j) B)

def weightsD (B j : Nat) := alignD j + thetaD (alignWidth B j) B

variable {v : Trace} {ρ : Env} {b d B j m i : Nat} {x y : Rat} {u z : Bus}

theorem half_spec (hx : Aligned v ρ b d B j u x) (hy : Aligned v ρ b d B j z y) :
    let w := alignWidth B j
    Spec v b (thetaB w B u z) (thetaN w B)
      (fun a => Code v ρ (b+thetaN w B) (d+thetaD w B) B a
        (Series.encode B (quant B (theta (1/2) x y)))) := by
  obtain ⟨A,⟨l,hl,el⟩,pa,ea⟩ := hx
  obtain ⟨D,⟨r,hr,er⟩,pd,ed⟩ := hy
  subst A D
  apply (thetaB_spec B hl hr).map
  intro a ha
  have hs : 0 < (2 : Rat)^(B-1+j) := Rat.pow_pos (by decide)
  exact ⟨_, ⟨_,ha,thetaWord_val ρ B l pd⟩,encode_eq (thetaQ_quant B pa pd hs ea.symm ed.symm)⟩

private theorem dummy_spec (hx : Aligned v ρ b d B j u x) (hz : Number v ρ b d B z 0) :
    let w := alignWidth B j
    Spec v b (seqB (thetaB w B u u) fun _ => pureB z) (thetaN w B)
      (fun a => Code v ρ (b+thetaN w B) (d+thetaD w B) B a (Series.encode B 0)) := by
  refine Spec.seq (m := 0) (half_spec hx hx) ?_
  intro _ _
  apply Spec.pure
  exact ⟨0,hz.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _), (Series.encode_zero B).symm⟩

variable {G : Net} {s : Bank} {Y : Values} {U : Lines}

theorem weightLane_spec (hg : Ordered G m) (hh : Half G m) (hi : i < m)
    (hu : ∀ l, l < m → Aligned v ρ b d B j (U l) (Y l)) (hz : Number v ρ b d B z 0) :
    let w := alignWidth B j
    Spec v b (weightLaneB w B i U z (G i)) (thetaN w B)
      (fun a => Code v ρ (b+thetaN w B) (d+thetaD w B) B a
        (Series.weightCodes B (weights G B Y) i)) := by
  have hv := hg i hi
  dsimp only [Series.weightCodes, weights]
  cases e : G i with
  | src _ | recip _ => exact dummy_spec (hu i hi) hz
  | avg a c p =>
    rw [e, Defect.Gate.Valid] at hv
    rw [hh i hi a c p e]
    exact half_spec (hu a (Nat.lt_trans hv.1 hi)) (hu c (Nat.lt_trans hv.2.1 hi))

theorem weights_spec (hg : Ordered G m) (hh : Half G m) (h : State v ρ b d B j m s Y) :
    Spec v b (weightsB G m B j s) (weightsN m B j)
      (fun a => Codes v ρ (b+weightsN m B j) (d+weightsD B j) B m a
        (Series.weightCodes B (weights G B Y))) := by
  let w := alignWidth B j
  dsimp only [weightsB, weightsN, weightsD, Codes]
  refine Spec.seq h.shiftBank_spec ?_
  intro U hu
  refine Spec.seq (zero_number (v := v) (ρ := ρ) (d := d) B) ?_
  intro z hz
  apply Spec.par (fun i a => Code v ρ (b+weightsN m B j) (d+weightsD B j) B a
    (Series.weightCodes B (weights G B Y) i))
  intro i hi
  have inc := Nat.le_add_right (b+m*alignN B j+zeroN B) (i*thetaN w B)
  have hu' := fun l hlt => (hu l hlt).mono (Nat.le_trans (Nat.le_add_right _ _) inc) (Nat.le_refl _)
  have hz' := hz.mono inc (Nat.add_le_add_left (show zeroD ≤ alignD j from Nat.le_add_right _ _) d)
  apply (weightLane_spec hg hh hi hu' hz').map
  intro a ha
  apply ha.mono _ (Nat.le_of_eq (Nat.add_assoc _ _ _))
  simpa only [weightsN, w, Nat.add_assoc] using end_lane hi (b+m*alignN B j+zeroN B) (thetaN w B)

#print axioms half_spec
#print axioms weightLane_spec
#print axioms weights_spec

end CCV.Mantissa
