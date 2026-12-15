import CCV.MixedKernel.Inverse
import CCV.MixedKernel.Jordan

namespace CCV.MixedKernel
open CCV.Sharing CCV.MixedCoefficients CCV.MixedCoefficients.Ports CCV.MixedClear CCV.MixedSeries

variable {v : Trace} {ρ : Env} {s d B n b c e L : Nat} {zero det : Port}
  {p X : Matrix n} {P Y : FMat n} {x y : Spin.Mat n}

/-- Both divisors in the left solve have positive numerators. The reciprocal
    is just wiring, and the only gates needed for division are the product. -/
private theorem divide_spec {u t : Port} {a f : Fraction} {r q : Rat}
    (hu : Entry v ρ s d B u a) (ht : Entry v ρ s d B t f)
    (ga : Good b a r) (gf : Good c f q) (hp : 0 < f.num) (hw : b+c ≤ B) :
    Spec v s (mulB B u (swap t)) (mulN B) (fun o =>
      Entry v ρ (s+mulN B) (d+mulD B) B o (fdiv a f)) := by
  have hf := gf.mono (by omega : c ≤ B)
  exact mul_spec hu (swap_spec ht hf.small hp) (ga.mono (by omega : b ≤ B)).small
    hf.inv.small ((ga.div gf).mono hw).small

private def solveLaneN (B : Nat) := mulN B + (minusN B + mulN B)
private def solveLaneD (B : Nat) := mulD B + (minusD B + mulD B)

/-- The scalar `u` and the reciprocal of `p.a` are shared across all lanes. -/
private def finishB (B : Nat) (zero : Port) (p X : Matrix n) (u : Port) : Build (Matrix n) :=
  seqB (lanesB n (solveLaneN B) fun i =>
    seqB (mulB B u (p.z i)) fun t =>
    seqB (minusB B zero (X.z i) t) fun r => mulB B r (swap p.a)) fun z =>
  pureB ⟨u,z⟩

private theorem finish_size (B : Nat) (zero : Port) (p X : Matrix n) (u : Port) (s : Nat) :
    (finishB B zero p X u s).size = n*solveLaneN B := by
  simp only [finishB, seqB, lanes_size, pureB, Nat.add_zero]

private theorem collect_spec {N D : Nat} {u : Port} {a : Fraction}
    {f : Fin n → Build Port} {z : Fin n → Fraction} (hu : Entry v ρ s d B u a)
    (h : ∀ i l, s ≤ l → Spec v l (f i) N (fun w => Entry v ρ (l+N) (d+D) B w (z i))) :
    Spec v s (seqB (lanesB n N f) fun w => pureB (⟨u,w⟩ : Matrix n)) (n*N)
      (fun o => MatrixAt v ρ (s+n*N) (d+D) B o ⟨a,z⟩) := by
  refine Spec.seq (m := 0) (lanes_spec h) ?_
  exact fun _ hz => Spec.pure ⟨hu.mono (Nat.le_add_right ..) (Nat.le_add_right ..),hz⟩

private theorem finish_spec {u : Port} {a : Fraction} {r : Rat}
    (hw : c+(e+b)+1+b ≤ B) (hz : Entry v ρ s d B zero fzero)
    (hp : MatrixAt v ρ s d B p P) (hX : MatrixAt v ρ s d B X Y)
    (gp : MGood b P x) (gX : MGood c Y y) (ha : 0 < P.a.num)
    (hu : Entry v ρ s d B u a) (gu : Good e a r) :
    Spec v s (finishB B zero p X u) (n*solveLaneN B) (fun o =>
      MatrixAt v ρ (s+n*solveLaneN B) (d+solveLaneD B) B o
        ⟨a,fun i => fdiv (fsub (Y.z i) (fmul a (P.z i))) P.a⟩) := by
  rw [finishB]
  refine collect_spec hu ?_
  intro i l hl
  have gt := gu.mul (gp.z i)
  rw [solveLaneN, solveLaneD, ← Nat.add_assoc l, ← Nat.add_assoc (l+mulN B),
    ← Nat.add_assoc d, ← Nat.add_assoc (d+mulD B)]
  refine Spec.seq (mul_spec (hu.mono hl (Nat.le_refl _)) ((hp.z i).mono hl (Nat.le_refl _))
    (gu.mono (by omega : e ≤ B)).small ((gp.z i).mono (by omega : b ≤ B)).small
    (gt.mono (by omega : e+b ≤ B)).small) ?_
  intro t ht
  have hs := Nat.le_trans hl (Nat.le_add_right l (mulN B))
  have hd := Nat.le_add_right d (mulD B)
  refine Spec.seq (minus_spec (hz.mono hs hd) ((hX.z i).mono hs hd) ht (gX.z i) gt (by omega)) ?_
  intro w hw'
  exact divide_spec hw' (hp.a.mono (Nat.le_trans hs (Nat.le_add_right ..))
    (Nat.le_trans hd (Nat.le_add_right ..))) ((gX.z i).sub gt) gp.a ha hw

/-- Solve with a precomputed determinant. Only one copy of the scalar
    `(p.a * X.a - dot p.z X.z) / det` is built before the vector lanes. -/
def mlinvFromB (B : Nat) (zero : Port) (p : Matrix n) (det : Port) (X : Matrix n) :
    Build (Matrix n) :=
  seqB (polarB B zero p X) fun t =>
  seqB (mulB B t (swap det)) (finishB B zero p X)

def mlinvFromN (B n : Nat) := polarN B n + (mulN B + n*solveLaneN B)
def mlinvFromD (B n : Nat) := polarD B n + (mulD B + solveLaneD B)

@[simp] theorem mlinvFrom_size (B : Nat) (zero : Port) (p : Matrix n) (det : Port)
    (X : Matrix n) (s : Nat) : (mlinvFromB B zero p det X s).size = mlinvFromN B n := by
  simp only [mlinvFromB, seqB, polar_size, mul_size, finish_size, mlinvFromN]

theorem mlinvFrom_spec (hn : 3 ≤ n) (hw : linvBits n b c ≤ B)
    (hz : Entry v ρ s d B zero fzero) (hp : MatrixAt v ρ s d B p P)
    (hX : MatrixAt v ρ s d B X Y) (gp : MGood b P x) (gX : MGood c Y y)
    (ha : 0 < P.a.num) (hd : 0 < (mdet P).num) (ht : Entry v ρ s d B det (mdet P)) :
    Spec v s (mlinvFromB B zero p det X) (mlinvFromN B n) (fun o =>
      MatrixAt v ρ (s+mlinvFromN B n) (d+mlinvFromD B n) B o (mlinv P Y)) := by
  dsimp only [linvBits] at hw
  have gt := (gp.a.mul gX.a).sub (good_dot gp.z gX.z)
  rw [mlinvFromB, mlinvFromN, mlinvFromD, ← Nat.add_assoc s, ← Nat.add_assoc (s+polarN B n),
    ← Nat.add_assoc d, ← Nat.add_assoc (d+polarD B n)]
  refine Spec.seq (polar_spec hn (by omega) hz hp hX gp gX) ?_
  intro t ht'
  have hs := Nat.le_add_right s (polarN B n)
  have he := Nat.le_add_right d (polarD B n)
  refine Spec.seq (m := n*solveLaneN B) (divide_spec ht' (ht.mono hs he) gt gp.det hd (by omega)) ?_
  intro u hu
  have hs' := Nat.le_trans hs (Nat.le_add_right _ (mulN B))
  have he' := Nat.le_trans he (Nat.le_add_right _ (mulD B))
  exact finish_spec hw (hz.mono hs' he') (advance hp hs' he') (advance hX hs' he')
    gp gX ha hu (gt.div gp.det)

theorem mlinvFromN_poly {B n : Nat → Nat} (hb : Poly B) (hn : Poly n) :
    Poly (fun i => mlinvFromN (B i) (n i)) := by
  have hm := mulN_poly hb
  exact (polarN_poly hb hn).add (hm.add (hn.mul (hm.add ((minusN_poly hb).add hm))))

theorem mlinvFromD_bound (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) (hn : n ≤ 2^L) :
    mlinvFromD B n ≤ 500*L^3 := by
  have := polarD_bound hl hw hn
  have := mulD_bound hl hw
  have := minusD_bound hl hw
  unfold mlinvFromD solveLaneD
  omega

def mlinvB (B : Nat) (zero : Port) (p X : Matrix n) : Build (Matrix n) :=
  seqB (mdetB B zero p) fun det => mlinvFromB B zero p det X

def mlinvN (B n : Nat) := mdetN B n + mlinvFromN B n
def mlinvD (B n : Nat) := mdetD B n + mlinvFromD B n

@[simp] theorem mlinv_size (B : Nat) (zero : Port) (p X : Matrix n) (s : Nat) :
    (mlinvB B zero p X s).size = mlinvN B n := by
  simp only [mlinvB, seqB, mdet_size, mlinvFrom_size, mlinvN]

theorem mlinv_spec (hn : 3 ≤ n) (hw : linvBits n b c ≤ B)
    (hz : Entry v ρ s d B zero fzero) (hp : MatrixAt v ρ s d B p P)
    (hX : MatrixAt v ρ s d B X Y) (gp : MGood b P x) (gX : MGood c Y y)
    (ha : 0 < P.a.num) (hd : 0 < (mdet P).num) :
    Spec v s (mlinvB B zero p X) (mlinvN B n) (fun o =>
      MatrixAt v ρ (s+mlinvN B n) (d+mlinvD B n) B o (mlinv P Y)) := by
  have ht : detBits n b ≤ B := by dsimp only [linvBits] at hw; omega
  rw [mlinvN, mlinvD, ← Nat.add_assoc s, ← Nat.add_assoc d]
  refine Spec.seq (mdet_spec hn ht hz hp gp) ?_
  have hs := Nat.le_add_right s (mdetN B n)
  have he := Nat.le_add_right d (mdetD B n)
  exact fun _ h => mlinvFrom_spec hn hw (hz.mono hs he) (advance hp hs he) (advance hX hs he)
    gp gX ha hd h

theorem mlinvN_poly {B n : Nat → Nat} (hb : Poly B) (hn : Poly n) :
    Poly (fun i => mlinvN (B i) (n i)) :=
  (mdetN_poly hb hn).add (mlinvFromN_poly hb hn)

theorem mlinvD_bound (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) (hn : n ≤ 2^L) :
    mlinvD B n ≤ 700*L^3 := by
  have := mdetD_bound hl hw hn
  have := mlinvFromD_bound hl hw hn
  unfold mlinvD
  omega

variable {H V : Matrix n} {R T : FMat n} {z : Spin.Mat n}

/-- The kernel for both the linear and quadratic terms of an inverse row. -/
def mkernelFromB (B : Nat) (zero : Port) (p : Matrix n) (det : Port) (H V : Matrix n) :
    Build (Matrix n) :=
  seqB (negativeB B zero H V) (mlinvFromB B zero p det)

def mkernelFromN (B n : Nat) := negativeN B n + mlinvFromN B n
def mkernelFromD (B n : Nat) := negativeD B n + mlinvFromD B n

@[simp] theorem mkernelFrom_size (B : Nat) (zero : Port) (p : Matrix n) (det : Port)
    (H V : Matrix n) (s : Nat) : (mkernelFromB B zero p det H V s).size = mkernelFromN B n := by
  simp only [mkernelFromB, seqB, negative_size, mlinvFrom_size, mkernelFromN]

theorem mkernelFrom_spec (hn : 3 ≤ n) (hw : kernelBits n b c e ≤ B)
    (hz : Entry v ρ s d B zero fzero) (hp : MatrixAt v ρ s d B p P)
    (hH : MatrixAt v ρ s d B H R) (hV : MatrixAt v ρ s d B V T)
    (gp : MGood b P x) (gH : MGood c R y) (gV : MGood e T z)
    (ha : 0 < P.a.num) (hd : 0 < (mdet P).num) (ht : Entry v ρ s d B det (mdet P)) :
    Spec v s (mkernelFromB B zero p det H V) (mkernelFromN B n) (fun o =>
      MatrixAt v ρ (s+mkernelFromN B n) (d+mkernelFromD B n) B o (mkernel P R T)) := by
  have hj : jordanBits n c e ≤ B := by dsimp only [kernelBits, linvBits] at hw; omega
  have gj := (gH.jordan gV).scl (Good.one 0).neg
  rw [Nat.zero_add] at gj
  rw [mkernelFromN, mkernelFromD, ← Nat.add_assoc s, ← Nat.add_assoc d]
  refine Spec.seq (negative_spec hn hj hz hH hV gH gV) ?_
  have hs := Nat.le_add_right s (negativeN B n)
  have he := Nat.le_add_right d (negativeD B n)
  exact fun _ h => mlinvFrom_spec hn hw (hz.mono hs he) (advance hp hs he) h
    gp gj ha hd (ht.mono hs he)

theorem mkernelFromN_poly {B n : Nat → Nat} (hb : Poly B) (hn : Poly n) :
    Poly (fun i => mkernelFromN (B i) (n i)) :=
  (negativeN_poly hb hn).add (mlinvFromN_poly hb hn)

theorem mkernelFromD_bound (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) (hn : n ≤ 2^L) :
    mkernelFromD B n ≤ 900*L^3 := by
  have := negativeD_bound hl hw hn
  have := mlinvFromD_bound hl hw hn
  unfold mkernelFromD
  omega

def mkernelB (B : Nat) (zero : Port) (p H V : Matrix n) : Build (Matrix n) :=
  seqB (mdetB B zero p) fun det => mkernelFromB B zero p det H V

def mkernelN (B n : Nat) := mdetN B n + mkernelFromN B n
def mkernelD (B n : Nat) := mdetD B n + mkernelFromD B n

@[simp] theorem mkernel_size (B : Nat) (zero : Port) (p H V : Matrix n) (s : Nat) :
    (mkernelB B zero p H V s).size = mkernelN B n := by
  simp only [mkernelB, seqB, mdet_size, mkernelFrom_size, mkernelN]

theorem mkernel_spec (hn : 3 ≤ n) (hw : kernelBits n b c e ≤ B)
    (hz : Entry v ρ s d B zero fzero) (hp : MatrixAt v ρ s d B p P)
    (hH : MatrixAt v ρ s d B H R) (hV : MatrixAt v ρ s d B V T)
    (gp : MGood b P x) (gH : MGood c R y) (gV : MGood e T z)
    (ha : 0 < P.a.num) (hd : 0 < (mdet P).num) :
    Spec v s (mkernelB B zero p H V) (mkernelN B n) (fun o =>
      MatrixAt v ρ (s+mkernelN B n) (d+mkernelD B n) B o (mkernel P R T)) := by
  have ht : detBits n b ≤ B := by dsimp only [kernelBits, linvBits] at hw; omega
  rw [mkernelN, mkernelD, ← Nat.add_assoc s, ← Nat.add_assoc d]
  refine Spec.seq (mdet_spec hn ht hz hp gp) ?_
  have hs := Nat.le_add_right s (mdetN B n)
  have he := Nat.le_add_right d (mdetD B n)
  exact fun _ h => mkernelFrom_spec hn hw (hz.mono hs he) (advance hp hs he)
    (advance hH hs he) (advance hV hs he) gp gH gV ha hd h

theorem mkernelN_poly {B n : Nat → Nat} (hb : Poly B) (hn : Poly n) :
    Poly (fun i => mkernelN (B i) (n i)) :=
  (mdetN_poly hb hn).add (mkernelFromN_poly hb hn)

theorem mkernelD_bound (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) (hn : n ≤ 2^L) :
    mkernelD B n ≤ 1100*L^3 := by
  have := mdetD_bound hl hw hn
  have := mkernelFromD_bound hl hw hn
  unfold mkernelD
  omega

#print axioms mlinvFrom_size
#print axioms mlinvFrom_spec
#print axioms mlinvFromN_poly
#print axioms mlinvFromD_bound
#print axioms mlinv_size
#print axioms mlinv_spec
#print axioms mlinvN_poly
#print axioms mlinvD_bound
#print axioms mkernelFrom_size
#print axioms mkernelFrom_spec
#print axioms mkernelFromN_poly
#print axioms mkernelFromD_bound
#print axioms mkernel_size
#print axioms mkernel_spec
#print axioms mkernelN_poly
#print axioms mkernelD_bound

end CCV.MixedKernel
