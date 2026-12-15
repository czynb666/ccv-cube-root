import CCV.Sharing.GridEnd
import CCV.Words.ProductsSigned

namespace CCV.Sharing
open Words Replay

/-- Sign extension by aliases only. At width zero the supplied zero gate is used. -/
def signWire (w z : Nat) (x : Bus) : Bus := fun i =>
  if w = 0 then z else x (min i (w-1))

def sMulWordB (H w : Nat) (x y : Bus) : Build Bus :=
  let m := 2*w
  seqB (parB m (shiftedPartialN m)
    (fun i => shiftedPartialB m i (signWire w 0 x) (signWire w 0 y)))
    (sumTreeB H H m m)

def sMulWordN (H w : Nat) := (2*w)*shiftedPartialN (2*w) + sumTreeN H H (2*w)

def sSumWideB (H t w n : Nat) (f : Nat → Bus) : Build Bus :=
  seqB (treeLitB false) fun z =>
  wordTreeB (addB H (w+t)) (fun _ => z) t n (fun i => signWire w z (f i))

def sDotWordB (H t w n : Nat) (x y : Nat → Bus) : Build Bus :=
  seqB (parB n (sMulWordN H w) (fun i => sMulWordB H w (x i) (y i)))
    (sSumWideB H t (2*w) n)

def sDotWordN (H t w n : Nat) := n*sMulWordN H w + sumWideN H t (2*w)

theorem sMulWordB_size (H w : Nat) (x y : Bus) (b : Nat) :
    (sMulWordB H w x y b).size = sMulWordN H w := by
  simp only [sMulWordB, seqB, parB, sumTreeB_size, sMulWordN]

theorem sSumWideB_size (H t w n : Nat) (f : Nat → Bus) (b : Nat) :
    (sSumWideB H t w n f b).size = sumWideN H t w :=
  congrArg (1 + ·) (wordTreeB_size (addB_size H (w+t)) (fun _ => b) t n
    (fun i => signWire w b (f i)) (b+1))

theorem sDotWordB_size (H t w n : Nat) (x y : Nat → Bus) (b : Nat) :
    (sDotWordB H t w n x y b).size = sDotWordN H t w n := by
  simp only [sDotWordB, seqB, parB, sSumWideB_size, sDotWordN]

variable {v : Trace} {ρ : Env} {b d w n H t : Nat} {x y : Word} {ax ay : Bus}
  {f g : Nat → Word} {af ag : Nat → Bus}

private theorem signDouble (hx : Rep v ρ b d w ax x) :
    Rep v ρ b d (2*w) (signWire w 0 ax) (signPad w x) := by
  intro i hi
  simp only [signWire, signPad, ite_eq_right (show ¬ w = 0 by omega)]
  exact hx _ (by omega)

theorem sMulWordB_spec (H : Nat) (hx : Rep v ρ b d w ax x) (hy : Rep v ρ b d w ay y) :
    Spec v b (sMulWordB H w ax ay) (sMulWordN H w)
      (fun a => Rep v ρ (b+sMulWordN H w) (d+timesD H) (2*w) a (sMulWord H w x y)) := by
  rw [sMulWordB, sMulWordN, timesD, mulWordD, ← Nat.add_assoc b, ← Nat.add_assoc d,
    sMulWord, mulWord]
  refine Spec.seq (parWords_spec (ρ := ρ) (w := 2*w) (d := d+shiftedPartialD)
    (f := fun i => shiftedPartial (2*w) i (signPad w x) (signPad w y)) ?_) ?_
  · intro i hi
    apply (shiftedPartialB_spec hi ((signDouble hx).mono (Nat.le_add_right _ _) (Nat.le_refl _))
      ((signDouble hy).mono (Nat.le_add_right _ _) (Nat.le_refl _))).map
    exact fun _ r => r.take (by omega)
  · exact fun _ r => sumTreeB_spec H H r

theorem sSumWideB_spec (H t : Nat) (hf : ∀ i, i < n → Rep v ρ b d w (af i) (f i)) :
    Spec v b (sSumWideB H t w n af) (sumWideN H t w)
      (fun a => Rep v ρ (b+sumWideN H t w) (d+sumWideD H t) (w+t) a
        (sSumWide (add H) t w n f)) := by
  rw [sSumWideB, sumWideN, sumTreeN, ← Nat.add_assoc b, sumWideD, sumTreeD, sSumWide, sumTree]
  refine Spec.seq (treeLitB_spec (ρ := ρ) false) ?_
  intro z hz
  have hz' := hz.mono (Nat.le_refl _) (Nat.zero_le d)
  refine wordTreeB_spec t (fun u r => addB_spec H u r) (fun _ _ => hz') ?_
  intro i hi j _
  unfold signWire signPad
  split
  · exact hz'
  · exact (hf i hi _ (by omega)).mono (Nat.le_succ b) (Nat.le_refl _)

theorem sDotWordB_spec (H t : Nat) (hf : ∀ i, i < n → Rep v ρ b d w (af i) (f i))
    (hg : ∀ i, i < n → Rep v ρ b d w (ag i) (g i)) :
    Spec v b (sDotWordB H t w n af ag) (sDotWordN H t w n)
      (fun a => Rep v ρ (b+sDotWordN H t w n) (d+dotWordD H H t) (2*w+t) a
        (sDotWord H t w n f g)) := by
  rw [sDotWordB, sDotWordN, dotWordD, ← Nat.add_assoc b, ← Nat.add_assoc d, sDotWord]
  refine Spec.seq (parWords_spec (ρ := ρ) (w := 2*w) (d := d+timesD H)
    (f := fun i => sMulWord H w (f i) (g i)) ?_) ?_
  · intro i hi
    exact sMulWordB_spec H ((hf i hi).mono (Nat.le_add_right _ _) (Nat.le_refl _))
      ((hg i hi).mono (Nat.le_add_right _ _) (Nat.le_refl _))
  · exact fun _ r => sSumWideB_spec H t r

theorem compile_sDotWordB {D : Dag} (xs : List Bool) (hw : 2*w+t ≤ 2^H) (hn : n ≤ 2^t)
    (hf : ∀ i, i < n → DivBus D w d (af i)) (hg : ∀ i, i < n → DivBus D w d (ag i)) :
    let p := sDotWordB H t w n af ag
    let C := compile D p
    let a := (p D.size).out
    C.size = D.size + sDotWordN H t w n ∧ Safe D.size (p D.size) ∧
      DivBus C (2*w+t) (d + dotWordD H H t) a ∧
      signedAt C xs (2*w+t) a = intSum n (fun i => signedAt D xs w (af i) * signedAt D xs w (ag i)) := by
  intro p C a
  have h := sDotWordB_spec H t (fun i hi => ((hf i hi).rep xs).extend (p D.size))
    (fun i hi => ((hg i hi).rep xs).extend (p D.size))
  obtain ⟨sz,safe,_,hr⟩ := compile_spec (d := D) (p := p) (x := xs) h
  refine ⟨sz,safe,?_,hr.signedAt_eq.trans (sval_sDotWord _ hw hn _ _)⟩
  exact fun i hi => ⟨Nat.lt_of_lt_of_le (hr i hi).lt (Nat.le_of_eq sz.symm), (hr i hi).depth⟩

theorem Poly.signedDot {W N A T : Nat → Nat} (hw : Poly W) (hn : Poly N)
    (ha : Short A) (ht : Short T) : Poly (fun i => sDotWordN (A i) (T i) (W i) (N i)) := by
  have m := (hw.twice.mul ((Poly.const 1).add hw.twice)).add (hw.twice.sum ha ha)
  exact (hn.mul m).add ((hw.twice.add ht.poly).sum ha ht)

#print axioms sMulWordB_spec
#print axioms sSumWideB_spec
#print axioms sDotWordB_spec
#print axioms compile_sDotWordB
#print axioms Poly.signedDot

end CCV.Sharing
