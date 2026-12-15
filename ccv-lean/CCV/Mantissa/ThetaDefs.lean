import CCV.Sharing.Div

namespace CCV.Mantissa
open Words Words.Bits Sharing

/-- Numerator of the dyadic weight. The division here is on naturals. -/
def thetaQ (B A D : Nat) : Nat := A * 2^B / (A+D)

theorem thetaQ_lt (B A : Nat) {D : Nat} (hD : 0 < D) : thetaQ B A D < 2^B := by
  apply (Nat.div_lt_iff_lt_mul (show 0 < A+D by omega)).mpr
  rw [Nat.mul_comm A]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

/-- One carry bit for the sum, even when the requested precision is zero. -/
def thetaWidth (w B : Nat) : Nat := w + B + 1

def thetaWord (w B : Nat) (x y : Word) : Word :=
  let W := thetaWidth w B
  let a := Wire.low w x
  let c := Wire.low w y
  divide W (Wire.push B a) (add (rounds W) a c)

/-- The same padded first bus feeds the shift and the prefix adder. -/
def thetaB (w B : Nat) (ax ay : Bus) : Build Bus :=
  let W := thetaWidth w B
  seqB (lowB W w ax) fun a =>
  seqB (lowB W w ay) fun c =>
  seqB (pushB W B a) fun num =>
  seqB (addB (rounds W) W a c) fun den =>
  divideB W num den

def thetaN (w B : Nat) : Nat :=
  let W := thetaWidth w B
  lowN W + (lowN W + (pushN W + (addN (rounds W) W + divideN W)))

def thetaD (w B : Nat) : Nat :=
  let W := thetaWidth w B
  lowD + addD (rounds W) + divideD W

theorem thetaB_size (w B : Nat) (ax ay : Bus) (b : Nat) :
    (thetaB w B ax ay b).size = thetaN w B := by
  simp only [thetaB, seqB, lowB_size, pushB_size, addB_size, divideB_size, thetaN]

theorem thetaB_spec {v : Trace} {ρ : Env} {b d w : Nat} {ax ay : Bus} {x y : Word}
    (B : Nat) (hx : Rep v ρ b d w ax x) (hy : Rep v ρ b d w ay y) :
    Spec v b (thetaB w B ax ay) (thetaN w B)
      (fun a => Rep v ρ (b+thetaN w B) (d+thetaD w B) B a (thetaWord w B x y)) := by
  have hBW : B ≤ thetaWidth w B := by unfold thetaWidth; omega
  dsimp only [thetaB, thetaN, thetaD, thetaWord]
  generalize thetaWidth w B = W at hBW ⊢
  refine Spec.seq (lowB_spec W hx) ?_
  intro a ha
  refine Spec.seq (lowB_spec W (hy.mono (Nat.le_add_right _ _) (Nat.le_refl _))) ?_
  intro c hc
  refine Spec.seq (pushB_spec B (ha.mono (Nat.le_add_right _ _) (Nat.le_refl _))) ?_
  intro num hn
  refine Spec.seq (addB_spec (rounds W) (ha.mono (by omega) (Nat.le_refl _))
    (hc.mono (by omega) (Nat.le_refl _))) ?_
  intro den hd
  have he : pushD ≤ addD (rounds W) := by unfold pushD addD; omega
  apply (divideB_spec (hn.mono (by omega) (Nat.add_le_add_left he _)) hd).map
  intro _ hr
  exact (hr.take hBW).mono (by omega) (by omega)

#print axioms thetaQ_lt
#print axioms thetaB_size
#print axioms thetaB_spec

end CCV.Mantissa
