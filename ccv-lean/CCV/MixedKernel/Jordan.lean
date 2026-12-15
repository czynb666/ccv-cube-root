import CCV.MixedKernel.Base
import CCV.MixedKernel.Dot

namespace CCV.MixedKernel
open CCV.Sharing CCV.MixedCoefficients CCV.MixedCoefficients.Ports CCV.MixedClear CCV.MixedSeries

variable {v : Trace} {ρ : Env} {s d B n b c : Nat} {zero : Port}

/-- The scalar and vector lanes use disjoint addresses but the same input depth. -/
private def assembleB (N : Nat) (a : Build Port) (z : Fin n → Build Port) : Build (Matrix n) :=
  seqB a fun u =>
  seqB (lanesB n N z) fun w => pureB ⟨u,w⟩

private theorem assemble_spec {A N D : Nat} {a : Build Port} {z : Fin n → Build Port}
    {X : FMat n} (ha : Spec v s a A (fun u => Entry v ρ (s+A) (d+D) B u X.a))
    (hz : ∀ (i : Fin n) (l : Nat), s ≤ l → Spec v l (z i) N (fun w =>
      Entry v ρ (l+N) (d+D) B w (X.z i))) :
    Spec v s (assembleB N a z) (A+n*N) (fun o => MatrixAt v ρ (s+(A+n*N)) (d+D) B o X) := by
  rw [← Nat.add_assoc s]
  refine Spec.seq ha ?_
  intro u hu
  refine Spec.seq (m := 0) (lanes_spec (x := X.z) (s := s+A)
    (fun i l hl => hz i l (Nat.le_trans (Nat.le_add_right ..) hl))) ?_
  exact fun _ hw => Spec.pure ⟨hu.mono (Nat.le_add_right ..) (Nat.le_refl _), hw⟩

/-- The independent right summand is a dot product or a second product. -/
private def prodAddB (B : Nat) (a t : Port) (p : Build Port) : Build Port :=
  seqB (mulB B a t) fun u => seqB p (plusB B u)

private theorem prodAdd_spec {N D E e : Nat} {a t : Port} {p : Build Port}
    {x y z : Fraction} {r q w : Rat}
    (ha : Entry v ρ s d B a x) (ht : Entry v ρ s d B t y)
    (gx : Good b x r) (gy : Good c y q) (gz : Good e z w) (hw : b+c+e+1 ≤ B)
    (hm : mulD B ≤ E) (hd : D ≤ E)
    (hp : Spec v (s+mulN B) p N (fun u => Entry v ρ (s+mulN B+N) (d+D) B u z)) :
    Spec v s (prodAddB B a t p) (mulN B + (N + plusN B)) (fun o =>
      Entry v ρ (s+(mulN B + (N + plusN B))) (d+(E + plusD B)) B o (fadd (fmul x y) z)) := by
  have gt := gx.mul gy
  have hxy := (gt.mono (by omega : b+c ≤ B)).small
  rw [← Nat.add_assoc s, ← Nat.add_assoc (s+mulN B), ← Nat.add_assoc d]
  refine Spec.seq (mul_spec ha ht (gx.mono (by omega : b ≤ B)).small
    (gy.mono (by omega : c ≤ B)).small hxy) ?_
  intro u hu
  refine Spec.seq hp ?_
  intro f hf
  exact plus_spec (hu.mono (Nat.le_add_right ..) (Nat.add_le_add_left hm d))
    (hf.mono (Nat.le_refl _) (Nat.add_le_add_left hd d)) hxy (gz.mono (by omega : e ≤ B)).small
    ((gt.add gz).mono hw).small

def mjordanB (B : Nat) (zero : Port) (H V : Matrix n) : Build (Matrix n) :=
  assembleB (mulN B + (mulN B + plusN B))
    (prodAddB B H.a V.a (fdotB B zero H V))
    (fun i => prodAddB B H.a (V.z i) (mulB B V.a (H.z i)))

def mjordanN (B n : Nat) :=
  (mulN B + (fdotN B n + plusN B)) + n * (mulN B + (mulN B + plusN B))
def mjordanD (B n : Nat) := max (mulD B) (fdotD B n) + plusD B

@[simp] theorem mjordan_size (B : Nat) (zero : Port) (H V : Matrix n) (s : Nat) :
    (mjordanB B zero H V s).size = mjordanN B n := by
  simp only [mjordanB, assembleB, prodAddB, seqB, pureB, lanes_size, fdot_size, mul_size,
    plus_size, Nat.add_zero, mjordanN]

variable {H V : Matrix n} {X Y : FMat n} {x y : Spin.Mat n}

theorem mjordan_spec (hn : 3 ≤ n) (hw : jordanBits n b c ≤ B) (hz : Entry v ρ s d B zero fzero)
    (hH : MatrixAt v ρ s d B H X) (hV : MatrixAt v ρ s d B V Y)
    (gH : MGood b X x) (gV : MGood c Y y) :
    Spec v s (mjordanB B zero H V) (mjordanN B n) (fun o =>
      MatrixAt v ρ (s+mjordanN B n) (d+mjordanD B n) B o (mjordan X Y)) := by
  unfold jordanBits at hw
  have hm := Nat.le_max_left (mulD B) (fdotD B n)
  unfold mjordanB mjordanN mjordanD
  refine assemble_spec ?_ ?_
  · have hs := Nat.le_add_right s (mulN B)
    exact prodAdd_spec hH.a hV.a gH.a gV.a (good_dot gH.z gV.z) (by omega) hm
      (Nat.le_max_right ..) (fdot_spec hn (by omega) (hz.mono hs (Nat.le_refl _))
        (advance hH hs (Nat.le_refl _)) (advance hV hs (Nat.le_refl _)) gH gV)
  · intro i l hl
    have hs := Nat.le_trans hl (Nat.le_add_right l (mulN B))
    have gt := gV.a.mul (gH.z i)
    exact prodAdd_spec (hH.a.mono hl (Nat.le_refl _)) ((hV.z i).mono hl (Nat.le_refl _))
      gH.a (gV.z i) gt (by omega) hm hm
      (mul_spec (hV.a.mono hs (Nat.le_refl _)) ((hH.z i).mono hs (Nat.le_refl _))
        (gV.a.mono (by omega : c ≤ B)).small ((gH.z i).mono (by omega : b ≤ B)).small
        (gt.mono (by omega : c+b ≤ B)).small)

/-- Multiplication by `-1/1` is literal fraction negation, even before reduction. -/
private theorem negUnit_spec {a : Port} {u : Fraction} {r : Rat}
    (hz : Entry v ρ s d B zero fzero) (ha : Entry v ρ s d B a u) (gu : Good B u r) :
    Spec v s (negB B zero a) (negN B) (fun o =>
      Entry v ρ (s+negN B) (d+negD B) B o (fmul (fneg fone) u)) := by
  have he : fmul (fneg fone) u = fneg u := by
    simp only [fmul, fneg, fone, Int.neg_mul, Int.one_mul, Nat.one_mul]
  rw [he]
  exact neg_spec hz ha gu.small

def negativeB (B : Nat) (zero : Port) (H V : Matrix n) : Build (Matrix n) :=
  seqB (mjordanB B zero H V) fun J =>
  assembleB (negN B) (negB B zero J.a) (fun i => negB B zero (J.z i))

def negativeN (B n : Nat) := mjordanN B n + (negN B + n * negN B)
def negativeD (B n : Nat) := mjordanD B n + negD B

@[simp] theorem negative_size (B : Nat) (zero : Port) (H V : Matrix n) (s : Nat) :
    (negativeB B zero H V s).size = negativeN B n := by
  simp only [negativeB, assembleB, seqB, pureB, mjordan_size, lanes_size, neg_size,
    Nat.add_zero, negativeN]

theorem negative_spec (hn : 3 ≤ n) (hw : jordanBits n b c ≤ B) (hz : Entry v ρ s d B zero fzero)
    (hH : MatrixAt v ρ s d B H X) (hV : MatrixAt v ρ s d B V Y)
    (gH : MGood b X x) (gV : MGood c Y y) :
    Spec v s (negativeB B zero H V) (negativeN B n) (fun o =>
      MatrixAt v ρ (s+negativeN B n) (d+negativeD B n) B o (mscl (fneg fone) (mjordan X Y))) := by
  have gJ := (gH.jordan gV).mono hw
  have hz' := hz.mono (Nat.le_add_right s (mjordanN B n)) (Nat.le_add_right d (mjordanD B n))
  rw [negativeN, negativeD, ← Nat.add_assoc s, ← Nat.add_assoc d]
  refine Spec.seq (mjordan_spec hn hw hz hH hV gH gV) ?_
  intro J hJ
  refine assemble_spec (negUnit_spec hz' hJ.a gJ.a) ?_
  exact fun i _ hl => negUnit_spec (hz'.mono hl (Nat.le_refl _))
    ((hJ.z i).mono hl (Nat.le_refl _)) (gJ.z i)

theorem mjordanN_poly {B n : Nat → Nat} (hb : Poly B) (hn : Poly n) :
    Poly (fun i => mjordanN (B i) (n i)) := by
  have hm := mulN_poly hb
  have hp := plusN_poly hb
  exact (hm.add ((fdotN_poly hb hn).add hp)).add (hn.mul (hm.add (hm.add hp)))

theorem negativeN_poly {B n : Nat → Nat} (hb : Poly B) (hn : Poly n) :
    Poly (fun i => negativeN (B i) (n i)) := by
  have h := negN_poly hb
  exact (mjordanN_poly hb hn).add (h.add (hn.mul h))

theorem mjordanD_bound {B n L : Nat} (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) (hn : n ≤ 2^L) :
    mjordanD B n ≤ 300*L^3 := by
  have hm := mulD_bound hl hw
  have hp := plusD_bound hl hw
  have hd := fdotD_bound hl hw hn
  unfold mjordanD
  omega

theorem negativeD_bound {B n L : Nat} (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) (hn : n ≤ 2^L) :
    negativeD B n ≤ 400*L^3 := by
  have hj := mjordanD_bound hl hw hn
  have hg := negD_bound hl hw
  unfold negativeD
  omega

#print axioms mjordan_size
#print axioms mjordan_spec
#print axioms mjordanN_poly
#print axioms mjordanD_bound
#print axioms negative_size
#print axioms negative_spec
#print axioms negativeN_poly
#print axioms negativeD_bound

end CCV.MixedKernel
