import CCV.SeriesDag.Route
import CCV.SeriesDag.Eval

namespace CCV.SeriesDag.Dynamic
open Sharing Series Mantissa

def ratesB (m B j : Nat) (p : Pins) (s : Bank) : Build Lines :=
  seqB (shiftBankB m B j s) fun u =>
  seqB (zeroB B) fun z =>
  seqB (pairsB m B j u) fun a =>
  parB m (routeN B m) (routeB B m p z a)

def ratesN (m B j : Nat) := m*alignN B j + (zeroN B + (pairsN m B j + m*routeN B m))
def ratesD (m B j : Nat) := weightsD B j + routeD B m

def stepB (m B j : Nat) (p : Pins) (s : Bank) : Build Bank :=
  seqB (ratesB m B j p s) fun q => seqB (evalB B m p q) (advanceB m B j s)

def stepN (m B j : Nat) := ratesN m B j + (evalN B m + advanceN m B j)
def extraD (m B : Nat) := routeD B m + evalD B m

def iterateB (m B : Nat) (p : Pins) : Nat → Build Bank
  | 0 => startB B
  | j+1 => seqB (iterateB m B p j) (stepB m B j p)

def iterateN (m B : Nat) := accumulate (startN B) (stepN m B)

/-- The graph gets only the mask addresses, m and the continuation length.
    No parent index, source sign or weight is part of its static data. -/
def runB (m h : Nat) (p : Pins) : Build Bus :=
  let B := Defect.bits m h
  seqB (iterateB m B p h) (testB m B h)

def runN (m h : Nat) := iterateN m (Defect.bits m h) h + testN m (Defect.bits m h) h
def runD (m h : Nat) := circuitD m h (extraD m (Defect.bits m h))

variable {v : Trace} {ρ : Env} {b d m B j : Nat} {p : Pins} {s : Bank} {G : Defect.Net}
  {Y : Defect.Values} {q : Lines} {w : IVec}

theorem rates_spec (hg : Defect.Ordered G m) (hh : Half G m)
    (hp : Knows v ρ b d m p (layout G)) (hs : State v ρ b d B j m s Y) :
    Spec v b (ratesB m B j p s) (ratesN m B j) (fun q =>
      Codes v ρ (b+ratesN m B j) (d+ratesD m B j) B m q (weightCodes B (Defect.weights G B Y))) := by
  rw [ratesB, ratesN, ratesD, weightsD, ← Nat.add_assoc b, ← Nat.add_assoc (b+m*alignN B j),
    ← Nat.add_assoc (b+m*alignN B j+zeroN B), ← Nat.add_assoc d, ← Nat.add_assoc d]
  refine Spec.seq hs.shiftBank_spec ?_
  intro u hu
  refine Spec.seq (zero_number (v := v) (ρ := ρ) (d := d) B) ?_
  intro z hz
  refine Spec.seq (pairs_spec (U := u) (Y := Y) (B := B) (j := j)
    (fun a ha => (hu a ha).mono (Nat.le_add_right _ _) (Nat.le_refl _))) ?_
  intro A hA
  apply parCodes
  intro i hi
  let b' := b+m*alignN B j+zeroN B+pairsN m B j+i*routeN B m
  let d' := d+alignD j+thetaD (alignWidth B j) B
  have h0 : d+zeroD ≤ d' := by unfold d' zeroD alignD lowD; omega
  have hz' : Code v ρ b' d' B z 0 := ⟨0,hz.mono (by unfold b'; omega) h0,rfl⟩
  exact route_spec hg hh hi (hp.mono (by omega) (by omega)) hz'
    (fun a ha c hc => (hA a ha c hc).mono (Nat.le_add_right _ _) (Nat.le_refl _))

theorem factors_spec (hg : Defect.Ordered G m) (hu : Defect.tau B ≤ 1/32)
    (hp : Knows v ρ b d m p (layout G)) (hq : Codes v ρ b d B m q w) :
    Spec v b (evalB B m p q) (evalN B m) (fun u =>
      Codes v ρ (b+evalN B m) (d+evalD B m) (factorWidth B m) m u (numerator G m B w)) := by
  apply (eval_spec (layout_topo hg) hp hq).map
  intro u he i hi
  obtain ⟨_,hr,eq⟩ := he i hi
  obtain ⟨hpos,hfit⟩ := numerator_range hg hu hq hi
  exact low_signed hr eq (factor_le_series B (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)) hpos hfit

theorem step_spec (hg : Defect.Ordered G m) (hh : Half G m) (hB : 1 ≤ B) (hu : Defect.tau B ≤ 1/32)
    (hp : Knows v ρ b d m p (layout G)) (hs : State v ρ b d B j m s Y) :
    Spec v b (stepB m B j p s) (stepN m B j) (fun r =>
      State v ρ (b+stepN m B j) (d+roundD m B (extraD m B) j) B (j+1) m r
        (Defect.advance G B (Defect.taylor G m B) Y)) := by
  rw [stepB, stepN, roundD, extraD, ← Nat.add_assoc (weightsD B j), ← Nat.add_assoc b,
    ← Nat.add_assoc (b+ratesN m B j), ← Nat.add_assoc d, ← Nat.add_assoc d]
  refine Spec.seq (rates_spec hg hh hp hs) ?_
  intro q hq
  refine Spec.seq (factors_spec hg hu (hp.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hq) ?_
  intro u hn
  exact advance_spec hg hB hu
    (fun i hi => (hs i hi).mono (by omega) (by omega)) hn

theorem iterate_spec (hg : Defect.Ordered G m) (hh : Half G m)
    (hp : Knows v ρ b d m p (layout G)) (h j : Nat) :
    let B := Defect.bits m h
    Spec v b (iterateB m B p j) (iterateN m B j) (fun a =>
      State v ρ (b+iterateN m B j) (d+bankD m B (extraD m B) j) B j m a (Defect.stage G m h j)) := by
  intro B
  induction j with
  | zero =>
    apply (start_spec (v := v) (ρ := ρ) (b := b) (m := m) (Defect.bits_pos m h)).map
    exact fun _ hs i hi => (hs i hi).mono (Nat.le_refl _) (Nat.le_add_left 1 d)
  | succ j ih =>
    change Spec v b (seqB (iterateB m B p j) (stepB m B j p)) (iterateN m B j+stepN m B j)
      (fun a => State v ρ (b+(iterateN m B j+stepN m B j))
        (d+(bankD m B (extraD m B) j + roundD m B (extraD m B) j)) B (j+1) m a (Defect.stage G m h (j+1)))
    rw [← Nat.add_assoc b, ← Nat.add_assoc d]
    refine Spec.seq ih ?_
    exact fun _ hs => step_spec hg hh (Defect.bits_pos m h) (Defect.tau_bits_le m h)
      (hp.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hs

theorem run_spec (hg : Defect.Ordered G m) (hh : Half G m)
    (hp : Knows v ρ b d m p (layout G)) (h : Nat) :
    Spec v b (runB m h p) (runN m h) (fun a =>
      Answers v (b+runN m h) (d+runD m h) m a (Defect.approx G m h)) := by
  dsimp only [runB,runN,runD,circuitD]
  rw [← Nat.add_assoc b, ← Nat.add_assoc d]
  exact Spec.seq (iterate_spec hg hh hp h h) fun _ hs => test_spec (Defect.bits_pos m h) hs

#print axioms rates_spec
#print axioms factors_spec
#print axioms step_spec
#print axioms iterate_spec
#print axioms run_spec

end CCV.SeriesDag.Dynamic
