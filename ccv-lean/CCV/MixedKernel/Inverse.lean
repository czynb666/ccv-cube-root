import CCV.MixedKernel.Base
import CCV.MixedKernel.Dot

namespace CCV.MixedKernel
open CCV.Sharing CCV.MixedCoefficients CCV.MixedCoefficients.Ports CCV.MixedClear CCV.MixedSeries

variable {v : Trace} {ρ : Env} {s d B n b c L : Nat} {zero det : Port}
  {p X : Matrix n} {P Y : FMat n} {x y : Spin.Mat n}

/-- The scalar product and the vector dot product read only the inputs. -/
def polarB (B : Nat) (zero : Port) (p X : Matrix n) : Build Port :=
  seqB (mulB B p.a X.a) fun a =>
  seqB (fdotB B zero p X) fun z => minusB B zero a z

def polarN (B n : Nat) := mulN B + (fdotN B n + minusN B)
def polarD (B n : Nat) := max (mulD B) (fdotD B n) + minusD B

@[simp] theorem polar_size (B : Nat) (zero : Port) (p X : Matrix n) (s : Nat) :
    (polarB B zero p X s).size = polarN B n := by
  simp only [polarB, seqB, mul_size, fdot_size, minus_size, polarN]

theorem polar_spec (hn : 3 ≤ n) (hw : b+c+dotBits n b c+1 ≤ B)
    (hz : Entry v ρ s d B zero fzero) (hp : MatrixAt v ρ s d B p P)
    (hX : MatrixAt v ρ s d B X Y) (gp : MGood b P x) (gX : MGood c Y y) :
    Spec v s (polarB B zero p X) (polarN B n) (fun o =>
      Entry v ρ (s+polarN B n) (d+polarD B n) B o (fsub (fmul P.a Y.a) (fdot P.z Y.z))) := by
  have ga := gp.a.mul gX.a
  rw [polarN, polarD, ← Nat.add_assoc s, ← Nat.add_assoc (s+mulN B), ← Nat.add_assoc d]
  refine Spec.seq (mul_spec hp.a hX.a (gp.a.mono (by omega : b ≤ B)).small
    (gX.a.mono (by omega : c ≤ B)).small (ga.mono (by omega : b+c ≤ B)).small) ?_
  intro a ha
  have hs := Nat.le_add_right s (mulN B)
  refine Spec.seq (fdot_spec hn (by omega : dotBits n b c ≤ B) (hz.mono hs (Nat.le_refl d))
    (advance hp hs (Nat.le_refl d)) (advance hX hs (Nat.le_refl d)) gp gX) ?_
  intro z hZ
  have hs' := Nat.le_add_right (s+mulN B) (fdotN B n)
  exact minus_spec (hz.mono (Nat.le_trans hs hs') (Nat.le_add_right ..))
    (ha.mono hs' (Nat.add_le_add (Nat.le_refl d) (Nat.le_max_left ..)))
    (hZ.mono (Nat.le_refl _) (Nat.add_le_add (Nat.le_refl d) (Nat.le_max_right ..)))
    ga (good_dot gp.z gX.z) hw

theorem polarN_poly {B n : Nat → Nat} (hb : Poly B) (hn : Poly n) :
    Poly (fun i => polarN (B i) (n i)) :=
  (mulN_poly hb).add ((fdotN_poly hb hn).add (minusN_poly hb))

theorem polarD_bound (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) (hn : n ≤ 2^L) :
    polarD B n ≤ 200 * L^3 := by
  have := mulD_bound hl hw
  have := fdotD_bound hl hw hn
  have := minusD_bound hl hw
  unfold polarD
  omega

def mdetB (B : Nat) (zero : Port) (p : Matrix n) : Build Port := polarB B zero p p
def mdetN (B n : Nat) := polarN B n
def mdetD (B n : Nat) := polarD B n

@[simp] theorem mdet_size (B : Nat) (zero : Port) (p : Matrix n) (s : Nat) :
    (mdetB B zero p s).size = mdetN B n := polar_size B zero p p s

theorem mdet_spec (hn : 3 ≤ n) (hw : detBits n b ≤ B) (hz : Entry v ρ s d B zero fzero)
    (hp : MatrixAt v ρ s d B p P) (gp : MGood b P x) :
    Spec v s (mdetB B zero p) (mdetN B n) (fun o =>
      Entry v ρ (s+mdetN B n) (d+mdetD B n) B o (mdet P)) :=
  polar_spec hn hw hz hp hp gp gp

theorem mdetN_poly {B n : Nat → Nat} (hb : Poly B) (hn : Poly n) :
    Poly (fun i => mdetN (B i) (n i)) := polarN_poly hb hn

theorem mdetD_bound (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) (hn : n ≤ 2^L) :
    mdetD B n ≤ 200 * L^3 := polarD_bound hl hw hn

/-- All lanes share the reciprocal by aliasing the two determinant buses.
    Only the vector coordinates need a negation before multiplication. -/
def minvFromB (B : Nat) (zero : Port) (p : Matrix n) (det : Port) : Build (Matrix n) :=
  let q := swap det
  seqB (mulB B q p.a) fun a =>
  seqB (lanesB n (negN B + mulN B) fun i =>
    seqB (negB B zero (p.z i)) (mulB B q)) fun z => pureB ⟨a,z⟩

def minvFromN (B n : Nat) := mulN B + n * (negN B + mulN B)
def minvFromD (B _n : Nat) := negD B + mulD B

@[simp] theorem minvFrom_size (B : Nat) (zero : Port) (p : Matrix n) (det : Port) (s : Nat) :
    (minvFromB B zero p det s).size = minvFromN B n := by
  simp only [minvFromB, seqB, mul_size, lanes_size, pureB, Nat.add_zero, minvFromN]

private theorem attach_spec {N D : Nat} {a : Port} {f : Fin n → Build Port}
    (ha : Entry v ρ s (d+D) B a Y.a)
    (hf : ∀ (i : Fin n) (l : Nat), s ≤ l → Spec v l (f i) N (fun o =>
      Entry v ρ (l+N) (d+D) B o (Y.z i))) :
    Spec v s (seqB (lanesB n N f) fun z => pureB (⟨a,z⟩ : Matrix n)) (n*N) (fun o =>
      MatrixAt v ρ (s+n*N) (d+D) B o Y) := by
  refine Spec.seq (m := 0) (lanes_spec hf) ?_
  exact fun _ h => Spec.pure ⟨ha.mono (Nat.le_add_right ..) (Nat.le_refl _), h⟩

theorem minvFrom_spec (hw : invBits n b ≤ B) (hz : Entry v ρ s d B zero fzero)
    (hp : MatrixAt v ρ s d B p P) (gp : MGood b P x) (hd : 0 < (mdet P).num)
    (ht : Entry v ρ s d B det (mdet P)) :
    Spec v s (minvFromB B zero p det) (minvFromN B n) (fun o =>
      MatrixAt v ρ (s+minvFromN B n) (d+minvFromD B n) B o (minv P)) := by
  have go := gp.inv.mono hw
  unfold invBits at hw
  have gp' := gp.mono (by omega : b ≤ B)
  have gt := gp.det.mono (by omega : detBits n b ≤ B)
  have hq := swap_spec ht gt.small hd
  dsimp only [minvFromB, minvFromN]
  rw [← Nat.add_assoc s]
  refine Spec.seq (m := n * (negN B + mulN B))
    (mul_spec hq hp.a gt.inv.small gp'.a.small go.a.small) ?_
  intro a ha
  have he : mulD B ≤ minvFromD B n := Nat.le_add_left ..
  refine attach_spec (ha.mono (Nat.le_refl _) (Nat.add_le_add_left he d)) ?_
  intro i l hl
  have hs := Nat.le_trans (Nat.le_add_right s (mulN B)) hl
  rw [minvFromD, ← Nat.add_assoc l, ← Nat.add_assoc d]
  refine Spec.seq (neg_spec (hz.mono hs (Nat.le_refl d))
    ((hp.z i).mono hs (Nat.le_refl d)) (gp'.z i).small) ?_
  exact fun _ h => mul_spec (hq.mono (Nat.le_trans hs (Nat.le_add_right ..))
    (Nat.le_add_right ..)) h gt.inv.small (gp'.z i).neg.small (go.z i).small

theorem minvFromN_poly {B n : Nat → Nat} (hb : Poly B) (hn : Poly n) :
    Poly (fun i => minvFromN (B i) (n i)) := by
  have hm := mulN_poly hb
  exact hm.add (hn.mul ((negN_poly hb).add hm))

theorem minvFromD_bound (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) (_hn : n ≤ 2^L) :
    minvFromD B n ≤ 100 * L^3 := by
  have := negD_bound hl hw
  have := mulD_bound hl hw
  unfold minvFromD
  omega

def minvB (B : Nat) (zero : Port) (p : Matrix n) : Build (Matrix n) :=
  seqB (mdetB B zero p) (minvFromB B zero p)

def minvN (B n : Nat) := mdetN B n + minvFromN B n
def minvD (B n : Nat) := mdetD B n + minvFromD B n

@[simp] theorem minv_size (B : Nat) (zero : Port) (p : Matrix n) (s : Nat) :
    (minvB B zero p s).size = minvN B n := by
  simp only [minvB, seqB, mdet_size, minvFrom_size, minvN]

theorem minv_spec (hn : 3 ≤ n) (hw : invBits n b ≤ B) (hz : Entry v ρ s d B zero fzero)
    (hp : MatrixAt v ρ s d B p P) (gp : MGood b P x) (hd : 0 < (mdet P).num) :
    Spec v s (minvB B zero p) (minvN B n) (fun o =>
      MatrixAt v ρ (s+minvN B n) (d+minvD B n) B o (minv P)) := by
  have ht : detBits n b ≤ B := Nat.le_trans (Nat.le_add_right _ b) hw
  rw [minvN, minvD, ← Nat.add_assoc s, ← Nat.add_assoc d]
  refine Spec.seq (mdet_spec hn ht hz hp gp) ?_
  have hs := Nat.le_add_right s (mdetN B n)
  have he := Nat.le_add_right d (mdetD B n)
  exact fun _ h => minvFrom_spec hw (hz.mono hs he) (advance hp hs he) gp hd h

theorem minvN_poly {B n : Nat → Nat} (hb : Poly B) (hn : Poly n) :
    Poly (fun i => minvN (B i) (n i)) :=
  (mdetN_poly hb hn).add (minvFromN_poly hb hn)

theorem minvD_bound (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) (hn : n ≤ 2^L) :
    minvD B n ≤ 300 * L^3 := by
  have := mdetD_bound hl hw hn
  have := minvFromD_bound hl hw hn
  unfold minvD
  omega

#print axioms polar_size
#print axioms polar_spec
#print axioms polarN_poly
#print axioms polarD_bound
#print axioms mdet_size
#print axioms mdet_spec
#print axioms mdetN_poly
#print axioms mdetD_bound
#print axioms minvFrom_size
#print axioms minvFrom_spec
#print axioms minvFromN_poly
#print axioms minvFromD_bound
#print axioms minv_size
#print axioms minv_spec
#print axioms minvN_poly
#print axioms minvD_bound

end CCV.MixedKernel
