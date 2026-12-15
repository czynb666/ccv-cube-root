import CCV.MixedCoefficients.PortDot

namespace CCV.MixedKernel
open CCV.Sharing CCV.MixedCoefficients CCV.MixedCoefficients.Ports CCV.MixedClear CCV.MixedSeries

variable {n : Nat}

/-- Include the reconstructed last coordinate in the parallel products.
    `Ports.dotB` sums them in a balanced tree and multiplies by `n/(n-1)`. -/
def fdotB (B : Nat) (zero : Port) (H V : Matrix n) : Build Port :=
  Ports.dotB B zero H.z V.z

def fdotN (B n : Nat) := Ports.dotN B n
def fdotD (B n : Nat) := Ports.dotD B n

@[simp] theorem fdot_size (B : Nat) (zero : Port) (H V : Matrix n) (s : Nat) :
    (fdotB B zero H V s).size = fdotN B n :=
  Ports.dot_size B zero H.z V.z s

theorem fdot_spec {v : Trace} {ρ : Env} {s d B b c : Nat} {zero : Port}
    {H V : Matrix n} {X Y : FMat n} {x y : Spin.Mat n}
    (hn : 3 ≤ n) (hw : dotBits n b c ≤ B) (hz : Entry v ρ s d B zero fzero)
    (hH : MatrixAt v ρ s d B H X) (hV : MatrixAt v ρ s d B V Y)
    (gH : MGood b X x) (gV : MGood c Y y) :
    Spec v s (fdotB B zero H V) (fdotN B n) (fun o =>
      Entry v ρ (s+fdotN B n) (d+fdotD B n) B o (fdot X.z Y.z)) :=
  Ports.dot_spec (Nat.le_trans (by decide : 2 ≤ 3) hn) hw gH.z gV.z hz hH.z hV.z

theorem fdotN_poly {B n : Nat → Nat} (hb : Poly B) (hn : Poly n) :
    Poly (fun i => fdotN (B i) (n i)) :=
  Ports.dotN_poly hb hn

theorem fdotD_bound {B n L : Nat} (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) (hn : n ≤ 2^L) :
    fdotD B n ≤ 100 * L^3 :=
  Nat.le_trans (Ports.dotD_cubic hl hw hn) (Nat.mul_le_mul_right _ (by decide : 90 ≤ 100))

#print axioms fdot_size
#print axioms fdot_spec
#print axioms fdotN_poly
#print axioms fdotD_bound

end CCV.MixedKernel
