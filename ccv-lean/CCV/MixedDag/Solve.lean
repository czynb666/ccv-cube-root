import CCV.MixedDag.Ports
import CCV.MixedDag.Width
import CCV.MixedDag.Form
import CCV.MixedDag.Linear

namespace CCV.MixedDag
open Sharing Series SeriesDag MixedSeries

variable {v : Trace} {ρ : Env} {b d m n H r : Nat}
  {p : System Bus} {F : System Int} {z : Bus} {a : Lines} {x : IVec}

/-- This is the unmasked result. Its bound follows from the input vector,
    not from the next round boundary, which need not contain its high tail. -/
theorem pass_spec (hf : SmallSystem n H F) (hx : SmallVec n H x)
    (hp : ZSystem v ρ b d (workWidth n H) n p F) (hz : Z v ρ b d (workWidth n H) z 0)
    (ha : ZVec v ρ b d (workWidth n H) n a x) :
    let W := workWidth n H
    Spec v b (passB W m n p z a) (passN W n) (fun y =>
      ZVec v ρ (b+passN W n) (d+passD W n) W n y (step m n F x)) := by
  intro W
  obtain ⟨hf',hl⟩ := pass_fits (m := m) hf hx
  rw [passB, passN, passD, ← Nat.add_assoc b, ← Nat.add_assoc d]
  refine Spec.seq (form_spec (workWidth_pos n H) hf' hp hz ha) ?_
  intro A hA
  exact lin_spec (workWidth_pos n H) hl hA (hz.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    (hp.u.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem loop_spec (h : Bounds m n H F) (hp : ZSystem v ρ b d (workWidth n H) n p F)
    (hz : Z v ρ b d (workWidth n H) z 0) (hr : r ≤ rounds (n+1)) :
    let W := workWidth n H
    Spec v b (loopB W m n p z r) (r * passN W n) (fun a =>
      ZVec v ρ (b+r*passN W n) (d+r*passD W n) W n a (iterate m n F r)) := by
  intro W
  induction r with
  | zero =>
    simp only [loopB, iterate, Nat.zero_mul, Nat.add_zero]
    exact Spec.pure (fun _ _ => hz)
  | succ r ih =>
    rw [loopB, Nat.succ_mul r, Nat.succ_mul r, ← Nat.add_assoc b, ← Nat.add_assoc d]
    have hr' : r ≤ rounds (n+1) := Nat.le_of_lt hr
    refine Spec.seq (ih hr') ?_
    intro a ha
    have hb := Nat.le_add_right b (r * passN W n)
    have hd := Nat.le_add_right d (r * passD W n)
    refine matrixAlias_spec (pass_spec (m := m) h.inputs (h.at_round hr') (hp.mono hb hd)
      (hz.mono hb hd) ha) ?_
    intro y hy i hi
    dsimp only [iterate]
    split
    · exact hy i hi
    · exact hz.mono (Nat.le_trans hb (Nat.le_add_right _ _)) (Nat.le_trans hd (Nat.le_add_right _ _))

/-- Signed output on arbitrary earlier buses at any gate offset. -/
theorem solve_spec (h : Bounds m n H F) (hp : ZSystem v ρ b d (workWidth n H) n p F) :
    Spec v b (solveB m n H p) (solveN n H) (fun a =>
      ZVec v ρ (b+solveN n H) (d+solveD n H) (workWidth n H) n a (solve m n F)) := by
  dsimp only [solveB, solveN, solveD, solve]
  rw [← Nat.add_assoc b]
  refine Spec.seq (alu.lit (ρ := ρ) (d := d) (workWidth_pos n H) (signed_zero _)) ?_
  intro z hz
  exact loop_spec h (hp.mono (Nat.le_add_right _ _) (Nat.le_refl _)) hz (Nat.le_refl _)

theorem compact_spec (h : Bounds m n H F) (hp : ZSystem v ρ b d (H+2) n p F) :
    Spec v b (compactB m n H p) (solveN n H) (fun a =>
      ZVec v ρ (b+solveN n H) (d+solveD n H) (H+2) n a (solve m n F)) := by
  apply (solve_spec h (hp.pad (Nat.succ_pos _) (port_le_work n H))).map
  exact fun _ ha => ha.ports (h.at_round (Nat.le_refl _))

#print axioms pass_spec
#print axioms loop_spec
#print axioms solve_spec
#print axioms compact_spec

end CCV.MixedDag
