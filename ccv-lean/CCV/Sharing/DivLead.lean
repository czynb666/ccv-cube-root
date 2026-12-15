import CCV.Sharing.DivSize
import CCV.Sharing.Arith

namespace CCV.Sharing
open Words Words.Bits

variable {v : Trace} {ρ : Env} {b d t : Nat}

theorem divPickB_spec {test : Nat → Expr} {f : Nat → Word} {atst : Bus} {af : Nat → Bus}
    (ht : ∀ j, Bit v ρ b d (atst j) (test j)) (hf : ∀ j, Rep v ρ b d t (af j) (f j))
    (k lo : Nat) : Spec v b (divPickB t atst af k lo) (divPickN t k)
      (fun a => Rep v ρ (b+divPickN t k) (d+divPickD k) t a (Wire.pick test f k lo)) := by
  induction k generalizing b lo with
  | zero =>
    simp only [divPickB, divPickN, divPickD, Nat.pow_zero, Nat.sub_self, Nat.zero_mul,
      Nat.add_zero, Wire.pick]
    exact Spec.pure (hf lo)
  | succ k ih =>
    rw [divPickB, Wire.pick, divPickN_succ, divPickD, Nat.succ_mul, ← Nat.add_assoc d,
      ← Nat.add_assoc b, ← Nat.add_assoc (b + divPickN t k)]
    refine Spec.seq (ih ht hf (lo+2^k)) ?_
    intro hi hhi
    have hb := Nat.le_add_right b (divPickN t k)
    refine Spec.seq (ih (fun j => (ht j).mono hb (Nat.le_refl d))
      (fun j => (hf j).mono hb (Nat.le_refl d)) lo) ?_
    intro bot hbot
    have hc := (ht (lo+2^k)).mono (Nat.le_trans hb (Nat.le_add_right _ (divPickN t k)))
      (Nat.le_add_right _ (divPickD k))
    exact chooseB_spec hc (hhi.mono (Nat.le_add_right _ _) (Nat.le_refl _)) hbot

theorem activeB_spec {l r : Nat} {x y : Expr} (hl : Bit v ρ b d l x) (hr : Bit v ρ b d r y) :
    Spec v b (activeB l r) (slots 2)
      (fun a => Bit v ρ (b+slots 2) (d+3) a (.and x (.not y))) := by
  have h : Models v ρ b d (fun i => if i = 0 then l else r)
      (.and (.var 0) (.not (.var 1))) (.and x (.not y)) := .and (.var hl) (.not (.var hr))
  exact patch_spec h (Nat.le_refl 2)

theorem divLane_le {j W : Nat} (b n : Nat) (hj : j < W) : b + j*n + n ≤ b + W*n := by
  rw [Nat.add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right n hj) b

structure DivLeads (v : Trace) (ρ : Env) (b d H t W : Nat) (y : Word)
    (a : (Nat → Bus) × Bus × Nat) : Prop where
  unit : ∀ j, j < W → Rep v ρ b d t (a.1 j) (Wire.unitAt j)
  test : ∀ j, Bit v ρ b d (a.2.1 j) (threshold H t W y j)
  zero : Bit v ρ b d a.2.2 (.lit false)

theorem divLeadB_spec {ay : Bus} {y : Word} (H W : Nat) (hy : Rep v ρ b d t ay y) :
    Spec v b (divLeadB H t W ay) (divLeadN H t W)
      (DivLeads v ρ (b+divLeadN H t W) (d+divLeadD H) H t W y) := by
  rw [divLeadB, divLeadN, divLeadD]
  have hu : Spec v b (parB W (unitN t) (unitB t)) (W * unitN t)
      (fun u => ∀ j, j < W → Rep v ρ (b+W*unitN t) (d+unitD) t (u j) (Wire.unitAt j)) := by
    apply Spec.par (fun j a => Rep v ρ (b+W*unitN t) (d+unitD) t a (Wire.unitAt j))
    intro j hj
    apply (unitB_spec (ρ := ρ) (d := d) t j).map
    exact fun _ h => h.mono (divLane_le _ _ hj) (Nat.le_refl _)
  refine Spec.seq hu ?_
  intro u up
  let B := b + W*unitN t
  have ht : Spec v B (parB W (uleN H t) (fun j => uleB H t (u j) ay)) (W*uleN H t)
      (fun c => ∀ j, j < W → Bit v ρ (B+W*uleN H t) (d+unitD+uleD H) (c j)
        (ule H t (Wire.unitAt j) y)) := by
    apply Spec.par (fun j a => Bit v ρ (B+W*uleN H t) (d+unitD+uleD H) a
      (ule H t (Wire.unitAt j) y))
    intro j hj
    have h := (up j hj).mono (Nat.le_add_right _ (j*uleN H t)) (Nat.le_refl _)
    apply (uleB_spec H h (hy.mono (by omega) (by omega))).map
    exact fun _ hc => hc.mono (divLane_le _ _ hj) (Nat.le_refl _)
  refine Spec.seq ht ?_
  intro c cp
  refine Spec.seq (m := 0) (zeroB_spec (ρ := ρ) (d := d) 1) ?_
  intro z zp
  apply Spec.pure
  have hz := zp 0 (Nat.lt_succ_self 0)
  refine ⟨fun j hj => (up j hj).mono (by omega) (by omega), ?_, hz.mono (by omega) (by omega)⟩
  intro j
  change Bit _ _ _ _ (if j < W then c j else z 0) (threshold H t W y j)
  rw [threshold]
  split
  · exact (cp j ‹_›).mono (by omega) (by omega)
  · exact hz.mono (by omega) (by omega)

#print axioms divPickB_spec
#print axioms divLeadB_spec

end CCV.Sharing
