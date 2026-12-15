import CCV.Sharing.Tree
import CCV.Sharing.TreeWideDefs

namespace CCV.Sharing
open Words

variable {v : Trace} {ρ : Env} {b d w n z o : Nat} {x : Word} {ax : Bus}
  {f g : Nat → Word} {af ag : Nat → Bus}

theorem treeLow_rep (u : Nat) (hz : Bit v ρ b d z (.lit false)) (hx : Rep v ρ b d w ax x) :
    Rep v ρ b d u (treeLow w z ax) (Wire.low w x) := by
  intro j _
  unfold treeLow Wire.low
  split
  · exact hx j ‹_›
  · exact hz

theorem treeUnit_rep (u k : Nat) (hz : Bit v ρ b d z (.lit false)) (ho : Bit v ρ b d o (.lit true)) :
    Rep v ρ b d u (treeUnit z o k) (Wire.unitAt k) := by
  intro j _
  by_cases h : j = k
  · simpa [treeUnit, Wire.unitAt, h] using ho
  · simpa [treeUnit, Wire.unitAt, h] using hz

theorem sumWideB_spec (H t : Nat) (hf : ∀ i, i < n → Rep v ρ b d w (af i) (f i)) :
    Spec v b (sumWideB H t w n af) (sumWideN H t w)
      (fun a => Rep v ρ (b + sumWideN H t w) (d + sumWideD H t) (w+t) a
        (sumWide (add H) t w n f)) := by
  rw [sumWideB, sumWideN, sumTreeN, ← Nat.add_assoc b, sumWideD, sumTreeD, sumWide, sumTree]
  refine Spec.seq (treeLitB_spec (ρ := ρ) false) ?_
  intro z hz
  have hz' := hz.mono (Nat.le_refl _) (Nat.zero_le d)
  refine wordTreeB_spec t (fun u r => addB_spec H u r) (fun _ _ => hz') ?_
  exact fun i hi => treeLow_rep (w+t) hz' ((hf i hi).mono (Nat.le_succ b) (Nat.le_refl _))

theorem dotWordB_spec (H h t : Nat) (hf : ∀ i, i < n → Rep v ρ b d w (af i) (f i))
    (hg : ∀ i, i < n → Rep v ρ b d w (ag i) (g i)) :
    Spec v b (dotWordB H h t w n af ag) (dotWordN H h t w n)
      (fun a => Rep v ρ (b + dotWordN H h t w n) (d + dotWordD H h t) (2*w+t) a
        (dotWord (add H) h t w n f g)) := by
  rw [dotWordB, dotWordN, dotWordD, ← Nat.add_assoc b, ← Nat.add_assoc d, dotWord]
  refine Spec.seq (parWords_spec (ρ := ρ) (w := 2*w) (d := d + mulWordD H h)
    (f := fun i => mulWord (add H) h w (f i) (g i)) ?_) ?_
  · intro i hi
    exact mulWordB_spec H h ((hf i hi).mono (Nat.le_add_right _ _) (Nat.le_refl _))
      ((hg i hi).mono (Nat.le_add_right _ _) (Nat.le_refl _))
  · exact fun _ hp => sumWideB_spec H t hp

theorem prodLitsB_spec {a : Nat → Nat → Nat → Bus} (H h t : Nat)
    (hf : ∀ z o, Bit v ρ (b+2) d z (.lit false) → Bit v ρ (b+2) d o (.lit true) →
      ∀ i, i < n → Rep v ρ (b+2) d w (a z o i) (f i)) :
    Spec v b (prodLitsB H h t w n a) (prodTreeN H h t w)
      (fun r => Rep v ρ (b + prodTreeN H h t w) (d + prodTreeD H h t) w r
        (prodTree (add H) h t w n f)) := by
  rw [prodLitsB, prodTreeN, ← Nat.add_assoc b, Nat.add_assoc 1 1, prodTreeD, prodTree]
  refine Spec.seq (treeLitB_spec (ρ := ρ) false) ?_
  intro z hz
  refine Spec.seq (treeLitB_spec (ρ := ρ) true) ?_
  intro o ho
  have hz' := hz.mono (Nat.le_succ (b+1)) (Nat.zero_le d)
  have ho' := ho.mono (Nat.le_refl _) (Nat.zero_le d)
  refine wordTreeB_spec t ?_ (treeUnit_rep w 0 hz' ho') (hf z o hz' ho')
  intro B D x y u r hx hy
  exact (mulWordB_spec H h hx hy).map fun _ hr => hr.take (by omega)

theorem prodTreeB_spec (H h t : Nat) (hf : ∀ i, i < n → Rep v ρ b d w (af i) (f i)) :
    Spec v b (prodTreeB H h t w n af) (prodTreeN H h t w)
      (fun a => Rep v ρ (b + prodTreeN H h t w) (d + prodTreeD H h t) w a
        (prodTree (add H) h t w n f)) := by
  unfold prodTreeB
  exact prodLitsB_spec H h t fun _ _ _ _ i hi =>
    (hf i hi).mono (Nat.le_add_right b 2) (Nat.le_refl d)

theorem prodWideB_spec (H h t u : Nat) (hf : ∀ i, i < n → Rep v ρ b d w (af i) (f i)) :
    Spec v b (prodWideB H h t u w n af) (prodWideN H h t u)
      (fun a => Rep v ρ (b + prodWideN H h t u) (d + prodWideD H h t) u a
        (prodWide (add H) h t u w n f)) := by
  unfold prodWideB prodWide
  exact prodLitsB_spec H h t fun _ _ hz _ i hi =>
    treeLow_rep u hz ((hf i hi).mono (Nat.le_add_right b 2) (Nat.le_refl d))

theorem scalePowerB_spec (j : Nat) (c : Bool) :
    Spec v b (scalePowerB j c) (scalePowerN j)
      (fun a => Rep v ρ (b + scalePowerN j) (scalePowerD j) (4*j+1) a (scalePower j c)) := by
  rw [← Nat.zero_add (scalePowerD j)]
  simp only [scalePowerB, scalePowerN, scalePowerD, scalePower, prodWide]
  refine prodLitsB_spec _ _ _ ?_
  intro z o hz ho i _
  refine treeLow_rep _ hz (x := fun k => if k = 0 then .lit c else Wire.unitAt 3 k) ?_
  intro k hk
  by_cases h : k = 0
  · simp only [h, ite_true]
    cases c
    · exact hz
    · exact ho
  · simpa only [ite_eq_right h] using treeUnit_rep 4 3 hz ho k hk

#print axioms sumWideB_spec
#print axioms dotWordB_spec
#print axioms prodTreeB_spec
#print axioms prodWideB_spec
#print axioms scalePowerB_spec

end CCV.Sharing
