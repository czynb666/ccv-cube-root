import CCV.Sharing.TreeBase
import CCV.Sharing.Arith

namespace CCV.Sharing
open Words

variable {v : Trace} {ρ : Env} {b d w n m : Nat} {x y : Word} {ax ay : Bus}
  {f : Nat → Word} {af : Nat → Bus}

/-- Parallel lanes keep their depth bound and can all be read at the end of the block. -/
theorem parWords_spec {p : Nat → Build Bus}
    (h : ∀ i, i < n → Spec v (b+i*m) (p i) m (fun a => Rep v ρ (b+i*m+m) d w a (f i))) :
    Spec v b (parB n m p) (n*m) (fun a => ∀ i, i < n → Rep v ρ (b+n*m) d w (a i) (f i)) := by
  apply Spec.par (fun i a => Rep v ρ (b+n*m) d w a (f i))
  intro i hi
  apply (h i hi).map
  intro a ha
  have le := Nat.mul_le_mul_right m hi
  rw [Nat.succ_mul] at le
  exact ha.mono (by omega) (Nat.le_refl d)

theorem sumTreeB_spec (H t : Nat) (hf : ∀ i, i < n → Rep v ρ b d w (af i) (f i)) :
    Spec v b (sumTreeB H t w n af) (sumTreeN H t w)
      (fun a => Rep v ρ (b + sumTreeN H t w) (d + sumTreeD H t) w a
        (sumTree (add H) t n f)) := by
  rw [sumTreeB, sumTreeN, ← Nat.add_assoc b, sumTreeD, sumTree]
  refine Spec.seq (treeLitB_spec (ρ := ρ) false) ?_
  intro z hz
  refine wordTreeB_spec t (fun u r => addB_spec H u r) ?_ ?_
  · exact fun _ _ => hz.mono (Nat.le_refl _) (Nat.zero_le _)
  · exact fun i hi => (hf i hi).mono (Nat.le_succ _) (Nat.le_refl _)

theorem mulWordB_spec (H h : Nat) (hx : Rep v ρ b d w ax x) (hy : Rep v ρ b d w ay y) :
    Spec v b (mulWordB H h w ax ay) (mulWordN H h w)
      (fun a => Rep v ρ (b + mulWordN H h w) (d + mulWordD H h) (2*w) a
        (mulWord (add H) h w x y)) := by
  rw [mulWordB, mulWordN, mulWordD, ← Nat.add_assoc b, ← Nat.add_assoc d, mulWord]
  refine Spec.seq (parWords_spec (ρ := ρ) (w := 2*w) (d := d+shiftedPartialD)
    (f := fun i => shiftedPartial w i x y) ?_) ?_
  · intro i hi
    exact shiftedPartialB_spec hi (hx.mono (Nat.le_add_right _ _) (Nat.le_refl _))
      (hy.mono (Nat.le_add_right _ _) (Nat.le_refl _))
  · exact fun _ hr => sumTreeB_spec H h hr

theorem timesB_spec (H : Nat) (hx : Rep v ρ b d w ax x) (hy : Rep v ρ b d w ay y) :
    Spec v b (timesB H w ax ay) (timesN H w)
      (fun a => Rep v ρ (b + timesN H w) (d + timesD H) (2*w) a (Bits.times H w x y)) :=
  mulWordB_spec H H hx hy

#print axioms parWords_spec
#print axioms sumTreeB_spec
#print axioms mulWordB_spec
#print axioms timesB_spec

end CCV.Sharing
