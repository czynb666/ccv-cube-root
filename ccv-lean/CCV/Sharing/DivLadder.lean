import CCV.Sharing.DivSize
import CCV.Sharing.Tree

namespace CCV.Sharing
open Words Words.Bits

variable {v : Trace} {ρ : Env} {b d t : Nat} {ax ay aq : Bus} {x y q : Word}

/-- Narrow only the observed bus. The multiplier still builds the full product. -/
theorem timesLowB_spec (H : Nat) (hx : Rep v ρ b d t ax x) (hy : Rep v ρ b d t ay y) :
    Spec v b (timesB H t ax ay) (timesN H t)
      (fun a => Rep v ρ (b+timesN H t) (d+timesD H) t a (times H t x y)) :=
  (timesB_spec H hx hy).map (fun _ h => h.take (by omega))

theorem ladderStepB_spec (H j : Nat) (hp : Rep v ρ b d t ax x) (hg : Rep v ρ b d t ay y) :
    Spec v b (ladderStepB H t j ax ay) (ladderStepN H t) (fun a =>
      Rep v ρ (b+ladderStepN H t) (d+ladderStepD H) t a.1 (times H t x x) ∧
      Rep v ρ (b+ladderStepN H t) (d+ladderStepD H) t a.2
        (times H t (add H (Wire.unitAt j) x) y)) := by
  rw [ladderStepB, ladderStepN, ladderStepD]
  refine Spec.seq (timesLowB_spec H hp hp) ?_
  intro sq hs
  refine Spec.seq (unitB_spec (ρ := ρ) (d := d) t j) ?_
  intro u hu
  refine Spec.seq (addB_spec H hu (hp.mono (by omega) (by omega))) ?_
  intro sum ha
  refine Spec.seq (m := 0) (timesLowB_spec H ha (hg.mono (by omega) (by omega))) ?_
  intro prod hm
  apply Spec.pure
  exact ⟨hs.mono (by omega) (by omega), hm.mono (by omega) (by omega)⟩

theorem ladderD_succ (H k : Nat) : ladderD H (k+1) = ladderD H k + ladderStepD H := by
  rw [ladderD, Nat.succ_mul, ← Nat.add_assoc, ladderD]

theorem ladderB_spec (H s k : Nat) (hz : Rep v ρ b d t ax x) :
    Spec v b (ladderB H t s ax k) (ladderN H t k) (fun a =>
      Rep v ρ (b+ladderN H t k) (d+ladderD H k) t a.1 (ladder H t s x k).1 ∧
      Rep v ρ (b+ladderN H t k) (d+ladderD H k) t a.2 (ladder H t s x k).2) := by
  induction k with
  | zero =>
    simp only [ladderB, ladder, ladderN, ladderD, Nat.zero_mul, Nat.add_zero]
    refine Spec.seq (m := 0) (unitB_spec (ρ := ρ) (d := d) t 0) ?_
    intro u hu
    apply Spec.pure
    exact ⟨hz.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _), hu⟩
  | succ k ih =>
    rw [ladderB, ladder, ladderN_succ, ladderD_succ, ← Nat.add_assoc b, ← Nat.add_assoc d]
    refine Spec.seq ih ?_
    intro a ha
    exact ladderStepB_spec H (s * 2^k) ha.1 ha.2

theorem approxB_spec (H s k : Nat) (hx : Rep v ρ b d t ax x) (hy : Rep v ρ b d t ay y) :
    Spec v b (approxB H t s k ax ay) (approxN H t k)
      (fun a => Rep v ρ (b+approxN H t k) (d+approxD H k) t a (approx H t s k x y)) := by
  rw [approxB, approxN, approxD]
  refine Spec.seq (unitB_spec (ρ := ρ) (d := d) t s) ?_
  intro u hu
  refine Spec.seq (subB_spec H hu (hy.mono (by omega) (by omega))) ?_
  intro z hz
  refine Spec.seq (ladderB_spec H s k hz) ?_
  intro a ha
  refine Spec.seq (timesLowB_spec H (hx.mono (by omega) (by omega)) ha.2) ?_
  intro prod hp
  apply (dropB_spec (s * 2^k) hp).map
  exact fun _ h => h.mono (by omega) (by omega)

theorem incB_spec (H : Nat) (hq : Rep v ρ b d t aq q) :
    Spec v b (incB H t aq) (incN H t)
      (fun a => Rep v ρ (b+incN H t) (d+incD H) t a (inc H q)) := by
  rw [incB, incN, incD, ← Nat.add_assoc b, ← Nat.add_assoc d]
  refine Spec.seq (unitB_spec (ρ := ρ) (d := d) t 0) ?_
  intro u hu
  exact addB_spec H (hq.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hu

theorem repairB_spec (H : Nat) (hx : Rep v ρ b d t ax x) (hy : Rep v ρ b d t ay y)
    (hq : Rep v ρ b d t aq q) : Spec v b (repairB H t ax ay aq) (repairN H t)
      (fun a => Rep v ρ (b+repairN H t) (d+repairD H) t a (repair H t x y q)) := by
  rw [repairB, repairN, repairD]
  refine Spec.seq (incB_spec H hq) ?_
  intro r hr
  refine Spec.seq (timesLowB_spec H hr (hy.mono (by omega) (by omega))) ?_
  intro prod hp
  refine Spec.seq (uleB_spec H hp (hx.mono (by omega) (by omega))) ?_
  intro c hc
  apply (chooseB_spec hc (hr.mono (by omega) (by omega)) (hq.mono (by omega) (by omega))).map
  exact fun _ h => h.mono (by omega) (by omega)

theorem fixedB_spec (H s k : Nat) (hx : Rep v ρ b d t ax x) (hy : Rep v ρ b d t ay y) :
    Spec v b (fixedB H t s k ax ay) (fixedN H t k)
      (fun a => Rep v ρ (b+fixedN H t k) (d+fixedD H k) t a (fixed H t s k x y)) := by
  rw [fixedB, fixedN, fixedD, ← Nat.add_assoc b, ← Nat.add_assoc d]
  refine Spec.seq (approxB_spec H s k hx hy) ?_
  intro q hq
  exact repairB_spec H (hx.mono (by omega) (by omega)) (hy.mono (by omega) (by omega)) hq

#print axioms ladderStepB_spec
#print axioms ladderB_spec
#print axioms approxB_spec
#print axioms repairB_spec
#print axioms fixedB_spec

end CCV.Sharing
