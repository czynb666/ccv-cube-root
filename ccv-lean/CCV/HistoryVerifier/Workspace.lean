import CCV.HistoryVerifier.Program

namespace CCV.HistoryVerifier.Prog
open Replay Usage

variable {A : Type} (p : Prog A)

def cells (n : Nat) (t : Track) :=
  Run.peak p.step (fun s => (p.usage s).height t) p.start n + 1

theorem used (n : Nat) (t : Track) (k : Nat) : k < p.cells n t ↔
    ∃ i, i ≤ n ∧ ∃ s, Run.iter p.step p.start i = some s ∧ k ≤ (p.usage s).height t := by
  rw [cells, Nat.lt_succ_iff]
  constructor
  · intro hk
    obtain ⟨i, hi, s, hs, e⟩ := Run.peak_attained p.step (fun x => (p.usage x).height t) p.start n
    exact ⟨i, hi, s, hs, e.symm ▸ hk⟩
  · rintro ⟨i, hi, s, hs, hk⟩
    exact Nat.le_trans hk (Run.le_peak (cost := fun u => (p.usage u).height t) hi hs)

/-- Separate high-water marks. Each track has one bottom marker, and
    every payload is charged an extra bit for the reserved symbols. -/
def workspace (n : Nat) := Usage.sum fun t => t.width * p.cells n t

theorem workspace_le (n : Nat) :
    p.workspace n ≤ 32 * (Run.peak p.step p.cost p.start n + 1) := by
  apply Usage.sum_le
  intro t
  apply Nat.mul_le_mul_left
  apply Nat.succ_le_succ
  apply Run.peak_le_iff.mpr
  intro i hi s hs
  exact Nat.le_trans ((p.usage s).le t) (Run.le_peak hi hs)

variable {p} {b K D : Nat} {v : A}

theorem Runs.physical (r : p.Runs b v) (hb : b ≤ K*D) (hd : 0 < D) :
    ∃ n s, Run.iter p.step p.start n = some s ∧ p.step s = none ∧ p.read s = some v ∧
      Run.peak p.step p.cost p.start n ≤ 32*(K+1)*D ∧ p.workspace n ≤ 32*(K+1)*D := by
  obtain ⟨n, s, hs, hstop, hv, hp⟩ := r.measured
  have hw := p.workspace_le n
  refine ⟨n, s, hs, hstop, hv, ?_⟩
  simp only [Nat.mul_assoc 32, Nat.succ_mul K D]; omega

#print axioms used
#print axioms workspace_le
#print axioms Runs.physical

end CCV.HistoryVerifier.Prog
