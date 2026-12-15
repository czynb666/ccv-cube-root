import CCV.MixedCoefficients.Arithmetic

namespace CCV.MixedCoefficients
open CCV.Spin CCV.Sharing CCV.MixedSeries

variable {n k b c : Nat} {X Y : FMat n} {x y : Mat n} {s : Fraction} {t : Rat}

theorem MGood.mono (hx : MGood b X x) (h : b ≤ c) : MGood c X x :=
  ⟨hx.a.mono h, fun i => (hx.z i).mono h⟩

theorem MGood.scalar (hs : Good b s t) : MGood b (mscalar (n := n) s) (Spin.scalar t) :=
  ⟨hs, fun _ => Good.zero b⟩

theorem MGood.add (hx : MGood b X x) (hy : MGood c Y y) :
    MGood (b+c+1) (madd X Y) (Spin.add x y) :=
  ⟨hx.a.add hy.a, fun i => (hx.z i).add (hy.z i)⟩

theorem MGood.sub (hx : MGood b X x) (hy : MGood c Y y) :
    MGood (b+c+1) (msub X Y) (Spin.sub x y) :=
  ⟨hx.a.sub hy.a, fun i => (hx.z i).sub (hy.z i)⟩

theorem MGood.scl (hx : MGood b X x) (hs : Good c s t) :
    MGood (c+b) (mscl s X) (Spin.scl t x) :=
  ⟨hs.mul hx.a, fun i => hs.mul (hx.z i)⟩

theorem MGood.hat (hx : MGood b X x) : MGood b (mhat X) (Spin.hat x) :=
  ⟨hx.a, fun i => (hx.z i).neg⟩

theorem MGood.coord {X : FMat (k+1)} {x : Mat (k+1)} (hx : MGood b X x) (c : Nat) :
    Good b (mcoord X c) (MixedTensor.coord x c) := by
  cases c with
  | zero => exact hx.a
  | succ c =>
    simp only [mcoord, MixedTensor.coord]
    split
    · exact hx.z _
    · exact Good.zero b

section
variable {n b c : Nat → Nat}

theorem dotBits_poly (hn : Poly n) (hb : Poly b) (hc : Poly c) :
    Poly (fun i => dotBits (n i) (b i) (c i)) :=
  (hn.add ((hn.add (Poly.const 0)).add (Poly.const 1))).add
    (((hb.add hc).add (Poly.const 1)).mul hn)

theorem detBits_poly (hn : Poly n) (hb : Poly b) :
    Poly (fun i => detBits (n i) (b i)) :=
  ((hb.add hb).add (dotBits_poly hn hb hb)).add (Poly.const 1)

theorem invBits_poly (hn : Poly n) (hb : Poly b) :
    Poly (fun i => invBits (n i) (b i)) := (detBits_poly hn hb).add hb

end

#print axioms MGood.coord
#print axioms invBits_poly

end CCV.MixedCoefficients
