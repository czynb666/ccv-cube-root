import CCV.MixedClear.Common
import CCV.MixedClear.Lane
import CCV.MixedClear.Arrays
import CCV.MixedDag.Solve
import CCV.MixedDag.Allocation

namespace CCV.MixedClear
open Sharing SeriesDag MixedSeries MixedBridge

/-- Allocate the common product exactly once. All coefficient lanes read it. -/
def clearB (m n b : Nat) (p : System Port) : Build (Bus × System Bus) :=
  seqB (commonB n b p) fun z =>
  seqB (arraysB n m (laneN n b) (laneB m n b) z p) fun a => pureB (z,a)

def clearN (n b : Nat) := commonN n b + arraysN n (laneN n b)
def clearD (n b : Nat) := commonD n b + laneD n b

/-- The scaled integer vector stays in two's complement. Its decoding also
    needs the first output, the actual (unsigned) common denominator. -/
def runB (m n b : Nat) (p : System Port) : Build (Bus × MixedDag.Lines) :=
  seqB (clearB m n b p) fun a =>
  seqB (MixedDag.compactB m n (bits n b) a.2) fun y => pureB (a.1,y)

def runN (n b : Nat) := clearN n b + MixedDag.solveN n (bits n b)
def runD (n b : Nat) := clearD n b + MixedDag.solveD n (bits n b)

@[simp] theorem clear_size (m n b : Nat) (p : System Port) (s : Nat) :
    (clearB m n b p s).size = clearN n b := by
  simp only [clearB, seqB, pureB, common_size, arrays_size, Nat.add_zero, clearN]

@[simp] theorem run_size (m n b : Nat) (p : System Port) (s : Nat) :
    (runB m n b p s).size = runN n b := by
  simp only [runB, seqB, pureB, clear_size, MixedDag.compactB_size, Nat.add_zero, runN]

private theorem saved {α β : Type} (f : Build Bus) (g : Bus → Build α) (h : α → Build β) (s : Nat) :
    (seqB (seqB f fun z => seqB (g z) fun a => pureB (z,a))
      (fun a => seqB (h a.2) fun y => pureB (a.1,y)) s).out.1 = (f s).out := rfl

theorem run_den (m n b : Nat) (p : System Port) (s : Nat) :
    (runB m n b p s).out.1 = (commonB n b p s).out :=
  saved (commonB n b p) (fun z => arraysB n m (laneN n b) (laneB m n b) z p)
    (MixedDag.compactB m n (bits n b)) s

variable {v : Trace} {ρ : Env} {s d n b m : Nat} {p : System Port} {R : System Fraction}
  {F : System Rat}

/-- No sparsity or rational interpretation is needed to form the arrays. -/
theorem clear_spec (m : Nat) (h : SmallInput n b R) (hp : Inputs v ρ s d n b p R) :
    Spec v s (clearB m n b p) (clearN n b) (fun a =>
      U v ρ (s+clearN n b) (d+clearD n b) (width n b) a.1 (common n R) ∧
      MixedDag.ZSystem v ρ (s+clearN n b) (d+clearD n b) (width n b) n a.2 (integer m n R)) := by
  rw [clearB, clearN, clearD, ← Nat.add_assoc s, ← Nat.add_assoc d]
  refine Spec.seq (common_spec h hp) ?_
  intro z hz
  have hp' := hp.mono (Nat.le_add_right s (commonN n b)) (Nat.le_add_right d (commonD n b))
  refine matrixAlias_spec (arrays_spec (lane_spec m n b) h hp' hz) ?_
  exact fun _ ha => ⟨hz.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _), ha⟩

theorem run_spec_of_bounds (h : SmallInput n b R) (hp : Inputs v ρ s d n b p R)
    (hf : MixedDag.Bounds m n (bits n b) (integer m n R)) :
    Spec v s (runB m n b p) (runN n b) (fun a =>
      U v ρ (s+runN n b) (d+runD n b) (width n b) a.1 (common n R) ∧
      MixedDag.ZVec v ρ (s+runN n b) (d+runD n b) (width n b) n a.2
        (solve m n (integer m n R))) := by
  rw [runB, runN, runD, ← Nat.add_assoc s, ← Nat.add_assoc d]
  refine Spec.seq (clear_spec m h hp) ?_
  intro a ha
  refine matrixAlias_spec (MixedDag.compact_spec hf ha.2) ?_
  exact fun _ hy => ⟨ha.1.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _),hy⟩

/-- Only short input bounds and the rational system's order are required.
    In particular there is no assumption about the size of any iterate. -/
theorem run_spec (h : SmallInput n b R) (hr : Presents n R F) (ho : Ordered m n F)
    (hp : Inputs v ρ s d n b p R) :
    Spec v s (runB m n b p) (runN n b) (fun a =>
      U v ρ (s+runN n b) (d+runD n b) (width n b) a.1 (common n R) ∧
      MixedDag.ZVec v ρ (s+runN n b) (d+runD n b) (width n b) n a.2
        (solve m n (integer m n R))) :=
  run_spec_of_bounds h hp (MixedBridge.fits h hr ho)

#print axioms clear_size
#print axioms run_size
#print axioms run_den
#print axioms clear_spec
#print axioms run_spec

end CCV.MixedClear
