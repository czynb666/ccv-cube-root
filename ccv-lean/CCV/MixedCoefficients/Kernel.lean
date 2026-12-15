import CCV.MixedCoefficients.Inverse

namespace CCV.MixedCoefficients
open CCV.Spin CCV.Sharing

variable {n b c d : Nat}

def mjordan (H V : FMat n) : FMat n :=
  ⟨fadd (fmul H.a V.a) (fdot H.z V.z),
    fun i => fadd (fmul H.a (V.z i)) (fmul V.a (H.z i))⟩

/-- The explicit left Jordan solve, with total division at both denominators. -/
def mlinv (p X : FMat n) : FMat n :=
  let a := fdiv (fsub (fmul p.a X.a) (fdot p.z X.z)) (mdet p)
  ⟨a, fun i => fdiv (fsub (X.z i) (fmul a (p.z i))) p.a⟩

def mkernel (p H V : FMat n) := mlinv p (mscl (fneg fone) (mjordan H V))

def jordanBits (n b c : Nat) := b + c + dotBits n b c + 1 + (c + b)

def linvBits (n b c : Nat) :=
  let a := b + c + dotBits n b c + 1 + detBits n b
  c + (a + b) + 1 + b

def kernelBits (n b c d : Nat) := linvBits n b (jordanBits n c d)

variable {p H V : FMat n} {x y z : Mat n}

theorem MGood.jordan (hH : MGood b H x) (hV : MGood c V y) :
    MGood (jordanBits n b c) (mjordan H V) (Spin.jordan x y) := by
  refine ⟨?_, fun i => ?_⟩
  · exact ((hH.a.mul hV.a).add (good_dot hH.z hV.z)).mono (Nat.le_add_right _ _)
  · exact ((hH.a.mul (hV.z i)).add (hV.a.mul (hH.z i))).mono (by unfold jordanBits; omega)

theorem MGood.linv (hp : MGood b p x) (hH : MGood c H y) :
    MGood (linvBits n b c) (mlinv p H) (Spin.linv x y) := by
  have ha := ((hp.a.mul hH.a).sub (good_dot hp.z hH.z)).div hp.det
  exact ⟨ha.mono (by dsimp only [linvBits]; omega),
    fun i => ((hH.z i).sub (ha.mul (hp.z i))).div hp.a⟩

theorem MGood.kernel (hp : MGood b p x) (hH : MGood c H y) (hV : MGood d V z) :
    MGood (kernelBits n b c d) (mkernel p H V) (MixedTensor.kernel x y z) := by
  have h := (hH.jordan hV).scl (Good.one 0).neg
  rw [Nat.zero_add] at h
  exact hp.linv h

theorem jordanBits_poly {n b c : Nat → Nat} (hn : Poly n) (hb : Poly b) (hc : Poly c) :
    Poly (fun j => jordanBits (n j) (b j) (c j)) :=
  (((hb.add hc).add (dotBits_poly hn hb hc)).add (Poly.const 1)).add (hc.add hb)

theorem linvBits_poly {n b c : Nat → Nat} (hn : Poly n) (hb : Poly b) (hc : Poly c) :
    Poly (fun j => linvBits (n j) (b j) (c j)) := by
  have ha := (((hb.add hc).add (dotBits_poly hn hb hc)).add (Poly.const 1)).add (detBits_poly hn hb)
  exact ((hc.add (ha.add hb)).add (Poly.const 1)).add hb

theorem kernelBits_poly {n b c d : Nat → Nat} (hn : Poly n) (hb : Poly b) (hc : Poly c)
    (hd : Poly d) : Poly (fun j => kernelBits (n j) (b j) (c j) (d j)) :=
  linvBits_poly hn hb (jordanBits_poly hn hc hd)

#print axioms MGood.jordan
#print axioms MGood.linv
#print axioms MGood.kernel
#print axioms kernelBits_poly

end CCV.MixedCoefficients
