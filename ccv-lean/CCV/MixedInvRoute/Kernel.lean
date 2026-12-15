import CCV.MixedInvRoute.Selection
import CCV.MixedInvRoute.Words
import CCV.MixedKernel.Stage

namespace CCV.MixedInvRoute
open Sharing MixedSchedule
open Encoding.Extra.Mixed (Data)
open MixedBridge (precision realTape)
open MixedClear (Entry Port)
open MixedKernel (stageB stageN stageD stage_size)

/-- Both selectors use the same probe wire. The table is computed even on
    a miss, but with a definite matrix and with its output masked to 0/1. -/
def kernelB (P k t i c : Nat) (q : Col) (flag : Nat) (src : Bus) : Build Port :=
  seqB (safeB P k (q.parent (pad P) k) flag src) fun w =>
  seqB (stageB P k w) (finishB P t i c q flag)

def kernelN (P k : Nat) := safeN P k + (stageN P k + maskN (precision P k))
def kernelD (P k : Nat) := safeD + (stageD P k + maskD)

def kernelOut (P k s : Nat) := maskRoot (precision P k) (s+safeN P k+stageN P k)

@[simp] theorem kernel_size (P k t i c : Nat) (q : Col) (flag : Nat) (src : Bus) (s : Nat) :
    (kernelB P k t i c q flag src s).size = kernelN P k := by
  simp only [kernelB, kernelN, seqB, safe_size, stage_size, finishB, mask_size]

theorem kernel_out (P k t i c : Nat) (q : Col) (flag : Nat) (src : Bus) (s : Nat) :
    (kernelB P k t i c q flag src s).out = kernelOut P k s := by
  simp only [kernelB, kernelOut, seqB, safe_size, stage_size, finishB, mask_out]

variable {P k m i j s d flag : Nat} {v : Trace} {ρ : Env} {src : Bus}
  {b : Data m P (k+1)} {q : Col}

theorem kernel_spec (hn : 3 ≤ k+1) (ha : MixedInput.ok b = true) (hj : j ≤ stages P)
    (hf : Route.TapeWires v ρ s d (realTape hn b j) src)
    (hbit : Bit v ρ s d flag (.lit (active b i q))) (t c : Nat) :
    Spec v s (kernelB P k t i c q flag src) (kernelN P k) (fun x =>
      Entry v ρ (s+kernelN P k) (d+kernelD P k) (precision P k) x (target hn b j t i c q)) := by
  have hparent := q.parent_lt (k := k) (show 0 < pad P from Nat.le_max_left ..)
  obtain ⟨y,hu,hpos⟩ := safe_positive hn ha hj hparent (active_iff (b := b) (i := i) (q := q)).mp
  have hw : MixedCoefficients.entryBits k (bits P (k+1)) (width P (k+1)) (stages P)
      ≤ precision P k := Nat.le_refl _
  have ht := (MixedKernel.fits_entries hw).parent
  have hW : width P (k+1) ≤ precision P k + 2 := by unfold MixedCoefficients.loadBits at ht; omega
  rw [kernelN, kernelD, ← Nat.add_assoc s, ← Nat.add_assoc (s+safeN P k),
    ← Nat.add_assoc d, ← Nat.add_assoc (d+safeD)]
  refine Spec.seq (safe_spec hparent hf hbit) ?_
  intro w hwires
  refine Spec.seq (MixedKernel.row_spec hn hw (Nat.succ_pos _) hW hu hwires hpos) ?_
  intro o ho
  have hs := Nat.le_trans (Nat.le_add_right s (safeN P k)) (Nat.le_add_right _ (stageN P k))
  have hd := Nat.le_trans (Nat.le_add_right d safeD) (Nat.le_add_right _ (stageD P k))
  apply finish_spec ha (hbit.mono hs hd) ho _ t c
  intro he
  rw [ite_eq_left he]
  rfl

#print axioms kernel_size
#print axioms kernel_out
#print axioms kernel_spec

end CCV.MixedInvRoute
