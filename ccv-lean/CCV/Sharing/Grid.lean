import CCV.Sharing.DivQuotient
import CCV.Words.Twos

namespace CCV.Sharing
open Words Words.Bits

abbrev SignedBus := Nat × Bus

def SRep (v : Trace) (ρ : Env) (b d w : Nat) (a : SignedBus) (x : Signed) :=
  Bit v ρ b d a.1 x.sign ∧ Rep v ρ b d w a.2 x.mag

/-- A mux with the modular negative as one arm. The zero word is a one-hot
    source just above the observed width, as in `Words.Bits.unpack`. -/
def negateB (w s : Nat) (x : Bus) : Build Bus :=
  seqB (unitB w w) fun zero =>
  seqB (subB (rounds w) w zero x) fun neg =>
  chooseB w s neg x

def negateN (w : Nat) := unitN w + (subN (rounds w) w + chooseN w)
def negateD (w : Nat) := unitD + subD (rounds w) + chooseD

def unpackB : Nat → Bus → Build SignedBus
  | 0, x => seqB (treeLitB false) fun a => pureB (a, x)
  | w+1, x => seqB (negateB (w+1) (x w) x) fun y => pureB (x w, y)

def unpackN (w : Nat) := if w = 0 then 1 else negateN w
def unpackD (w : Nat) := negateD w

def packB (w : Nat) (a : SignedBus) : Build Bus :=
  seqB (lowB (w+1) w a.2) (negateB (w+1) a.1)

def packN (w : Nat) := lowN (w+1) + negateN (w+1)
def packD (w : Nat) := lowD + negateD (w+1)

def gridB (w : Nat) (x : SignedBus) (y g : Bus) : Build SignedBus :=
  seqB (timesB (rounds (2*w)) w x.2 g) fun prod =>
  seqB (lowB (2*w) w y) fun den =>
  seqB (nearestB (2*w) prod den) fun z => pureB (x.1,z)

def gridN (w : Nat) := timesN (rounds (2*w)) w + (lowN (2*w) + nearestN (2*w))
def gridD (w : Nat) := timesD (rounds (2*w)) + nearestD (2*w)

def gridTwosB (w : Nat) (x y g : Bus) : Build Bus :=
  seqB (unpackB w x) fun a =>
  seqB (gridB w a y g) (packB (2*w))

def gridTwosN (w : Nat) := unpackN w + (gridN w + packN (2*w))
def gridTwosD (w : Nat) := unpackD w + (gridD w + packD (2*w))

theorem negateB_size (w s : Nat) (x : Bus) (b : Nat) :
    (negateB w s x b).size = negateN w := rfl

theorem unpackB_size (w : Nat) (x : Bus) (b : Nat) :
    (unpackB w x b).size = unpackN w := by cases w <;> rfl

theorem packB_size (w : Nat) (a : SignedBus) (b : Nat) : (packB w a b).size = packN w := rfl

theorem gridB_size (w : Nat) (a : SignedBus) (y g : Bus) (b : Nat) :
    (gridB w a y g b).size = gridN w := by
  simp only [gridB, seqB, timesB_size, lowB_size, nearestB_size, pureB, Nat.add_zero, gridN]

theorem gridTwosB_size (w : Nat) (x y g : Bus) (b : Nat) :
    (gridTwosB w x y g b).size = gridTwosN w := by
  simp only [gridTwosB, seqB, unpackB_size, gridB_size, packB_size, gridTwosN]

variable {v : Trace} {ρ : Env} {b d w s : Nat} {ax ay ag : Bus} {x y g : Word}
    {sg : Expr} {az : SignedBus} {z : Signed}

theorem negateB_spec (hs : Bit v ρ b d s sg) (hx : Rep v ρ b d w ax x) :
    Spec v b (negateB w s ax) (negateN w) (fun u => Rep v ρ (b+negateN w) (d+negateD w) w u
      (Wire.choose sg (sub (rounds w) (Wire.unitAt w) x) x)) := by
  rw [negateB, negateN, negateD]
  refine Spec.seq (unitB_spec (ρ := ρ) (d := d) w w) ?_
  intro a ha
  refine Spec.seq (subB_spec (rounds w) ha (hx.mono (by omega) (by omega))) ?_
  intro u hu
  apply (chooseB_spec (hs.mono (by omega) (by omega)) hu (hx.mono (by omega) (by omega))).map
  exact fun _ h => h.mono (by omega) (by omega)

theorem unpackB_spec (hx : Rep v ρ b d w ax x) :
    Spec v b (unpackB w ax) (unpackN w)
      (fun a => SRep v ρ (b+unpackN w) (d+unpackD w) w a (unpack w x)) := by
  cases w with
  | zero =>
    rw [unpackB, unpack]
    refine Spec.seq (m := 0) (treeLitB_spec (ρ := ρ) false) ?_
    intro a ha
    exact Spec.pure ⟨ha.mono (Nat.le_refl _) (Nat.zero_le _), fun i hi => by omega⟩
  | succ w =>
    rw [unpackB, unpack]
    have hs := hx w (Nat.lt_succ_self _)
    refine Spec.seq (m := 0) (negateB_spec hs hx) ?_
    intro u hu
    exact Spec.pure ⟨hs.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _), hu⟩

theorem packB_spec (hz : SRep v ρ b d w az z) :
    Spec v b (packB w az) (packN w)
      (fun a => Rep v ρ (b+packN w) (d+packD w) (w+1) a (pack w z)) := by
  rw [packB, packN, packD, ← Nat.add_assoc b, ← Nat.add_assoc d]
  refine Spec.seq (lowB_spec (w+1) hz.2) ?_
  intro u hu
  exact negateB_spec (hz.1.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hu

theorem gridB_spec (hz : SRep v ρ b d w az z) (hy : Rep v ρ b d w ay y) (hg : Rep v ρ b d w ag g) :
    Spec v b (gridB w az ay ag) (gridN w)
      (fun a => SRep v ρ (b+gridN w) (d+gridD w) (2*w) a (grid w z y g)) := by
  rw [gridB, gridN, gridD]
  refine Spec.seq (timesB_spec (rounds (2*w)) hz.2 hg) ?_
  intro p hp
  refine Spec.seq (lowB_spec (2*w) (hy.mono (Nat.le_add_right _ _) (Nat.le_refl _))) ?_
  intro r hr
  have hd : lowD ≤ timesD (rounds (2*w)) := Nat.le_add_right 1 _
  refine Spec.seq (m := 0) (nearestB_spec (hp.mono (Nat.le_add_right _ _) (Nat.le_refl _))
    (hr.mono (Nat.le_refl _) (Nat.add_le_add_left hd d))) ?_
  intro u hu
  apply Spec.pure
  exact ⟨hz.1.mono (by omega) (by omega), hu.mono (by omega) (by omega)⟩

theorem gridTwosB_spec (hx : Rep v ρ b d w ax x) (hy : Rep v ρ b d w ay y)
    (hg : Rep v ρ b d w ag g) : Spec v b (gridTwosB w ax ay ag) (gridTwosN w)
      (fun u => Rep v ρ (b+gridTwosN w) (d+gridTwosD w) (2*w+1) u (gridTwos w x y g)) := by
  rw [gridTwosB, gridTwosN, gridTwosD, ← Nat.add_assoc b, ← Nat.add_assoc d,
    ← Nat.add_assoc (b + unpackN w), ← Nat.add_assoc (d + unpackD w)]
  refine Spec.seq (unpackB_spec hx) ?_
  intro a ha
  refine Spec.seq (gridB_spec ha (hy.mono (by omega) (by omega)) (hg.mono (by omega) (by omega))) ?_
  exact fun _ h => packB_spec h

/-- Direct root address; no need to build the preceding arithmetic to locate an output. -/
def gridRoot (b w i : Nat) : Nat :=
  let m := 2*w+1
  root (b + unpackN w + gridN w + lowN m + unitN m + subN (rounds m) m + i*slots 3) 3

theorem gridTwosB_root (w : Nat) (x y g : Bus) (b i : Nat) :
    (gridTwosB w x y g b).out i = gridRoot b w i := by
  simp only [gridTwosB, seqB, unpackB_size, gridB_size]
  rfl

#print axioms gridTwosB_size
#print axioms unpackB_spec
#print axioms packB_spec
#print axioms gridB_spec
#print axioms gridTwosB_spec
#print axioms gridTwosB_root

end CCV.Sharing
