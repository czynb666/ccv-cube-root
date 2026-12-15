import CCV.MixedCoefficients.PortDot

namespace CCV.MixedCoefficients.Ports
open CCV.Sharing CCV.MixedClear CCV.MixedSeries CCV.SeriesDag
open CCV.Slots.Mix (Stage Node)

variable {n k : Nat}

/-- The scalar product and the dot product use disjoint gates, and can
    both read the old coordinate buses at the incoming depth. -/
def detB (B : Nat) (zero : Port) (a : Matrix n) :=
  seqB (mulB B a.a a.a) fun sq =>
  seqB (dotB B zero a.z a.z) fun norm =>
  seqB (negB B zero norm) (plusB B sq)

def detN (B n : Nat) := mulN B + (dotN B n + (negN B + plusN B))
def detD (B n : Nat) := dotD B n + negD B + plusD B

@[simp] theorem det_size (B : Nat) (zero : Port) (a : Matrix n) (s : Nat) :
    (detB B zero a s).size = detN B n := by
  simp only [detB, seqB, mul_size, dot_size, negB, subB_size, pureB, Nat.add_zero, plus_size]
  rfl

variable {v : Trace} {ρ : Env} {s d B b : Nat} {zero : Port} {a : Matrix n}
  {x : FMat n} {r : Spin.Mat n}

theorem det_spec (hn : 2 ≤ n) (hw : detBits n b ≤ B) (hx : MGood b x r)
    (hz : Entry v ρ s d B zero fzero) (ha : MatrixAt v ρ s d B a x) :
    Spec v s (detB B zero a) (detN B n) (fun o =>
      Entry v ρ (s+detN B n) (d+detD B n) B o (mdet x)) := by
  have hd : dotBits n b b ≤ B := by unfold detBits at hw; omega
  have hu := (hx.a.mono (by unfold detBits at hw; omega : b ≤ B)).small
  have ht := ((hx.a.mul hx.a).mono (by unfold detBits at hw; omega : b+b ≤ B)).small
  have he := (good_dot hx.z hx.z).mono hd
  rw [detN, detD, ← Nat.add_assoc s, ← Nat.add_assoc (s+mulN B),
    ← Nat.add_assoc (s+mulN B+dotN B n), ← Nat.add_assoc d, ← Nat.add_assoc d]
  refine Spec.seq (mul_spec ha.a ha.a hu hu ht) ?_
  intro sq hsq
  have hs := Nat.le_add_right s (mulN B)
  have hv (i) := (ha.z i).mono hs (Nat.le_refl _)
  refine Spec.seq (dot_spec hn hd hx.z hx.z (hz.mono hs (Nat.le_refl _)) hv hv) ?_
  intro norm hnorm
  have hs' := Nat.le_add_right (s+mulN B) (dotN B n)
  refine Spec.seq (neg_spec (hz.mono (Nat.le_trans hs hs') (Nat.le_add_right _ _)) hnorm he.small) ?_
  intro neg hneg
  have hdep : d+mulD B ≤ d+dotD B n+negD B := by unfold dotD; omega
  exact plus_spec (hsq.mono (Nat.le_trans hs' (Nat.le_add_right _ _)) hdep) hneg ht he.neg.small
    (hx.det.mono hw).small

/-- Inputs shared by the exact parent inverse and the two divisions of
    the left Jordan solve. The aliases cost no additional gates. -/
def reciprocalB (B : Nat) (zero : Port) (a : Matrix n) :=
  seqB (detB B zero a) fun δ => pureB (swap δ, swap a.a)

theorem reciprocal_spec (hn : 2 ≤ n) (hw : detBits n b ≤ B) (hx : MGood b x r)
    (hz : Entry v ρ s d B zero fzero) (ha : MatrixAt v ρ s d B a x)
    (hp : 0 < x.a.num ∧ 0 < (mdet x).num) :
    Spec v s (reciprocalB B zero a) (detN B n) (fun o =>
      Entry v ρ (s+detN B n) (d+detD B n) B o.1 (finv (mdet x)) ∧
      Entry v ρ (s+detN B n) (d+detD B n) B o.2 (finv x.a)) := by
  have hu := hx.a.mono (by unfold detBits at hw; omega : b ≤ B)
  unfold reciprocalB
  refine matrixAlias_spec (g := fun δ => (swap δ, swap a.a)) (det_spec hn hw hx hz ha) ?_
  intro δ hδ
  exact ⟨swap_spec hδ (hx.det.mono hw).small hp.2,
    (swap_spec ha.a hu.small hp.1).mono (Nat.le_add_right ..) (Nat.le_add_right ..)⟩

theorem stage_reciprocals {hn : 3 ≤ k+1} {p L g i : Nat} {r D e : Rat}
    {nodes : List (Node (k+1))} {y : Nat → Spin.Coordinates.Data k} {u : Nat → WordsIn k}
    {a : Matrix (k+1)} (H : Stage hn r nodes y L g D e) (hi : i < nodes.length)
    (hu : Stored p b (u i) (y i)) (hw : detBits (k+1) (loadBits k p b) ≤ B)
    (hz : Entry v ρ s d B zero fzero) (ha : MatrixAt v ρ s d B a (load p (u i))) :
    let x := load p (u i)
    let endPos := s+detN B (k+1)
    let depth := d+detD B (k+1)
    Spec v s (reciprocalB B zero a) (detN B (k+1)) (fun o =>
      Entry v ρ endPos depth B o.1 (finv (mdet x)) ∧ Entry v ρ endPos depth B o.2 (finv x.a)) :=
  reciprocal_spec (by omega) hw (good_load hu) hz ha (stage_divisors H hi hu)

theorem detN_poly {B n : Nat → Nat} (hb : Poly B) (hn : Poly n) :
    Poly (fun i => detN (B i) (n i)) := by
  have hw := hb.add (Poly.const 2)
  exact (mulN_poly hb).add ((dotN_poly hb hn).add
    ((hw.minus (rounds_short hw)).add (plusN_poly hb)))

theorem detD_cubic {L : Nat} (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) (hn : n ≤ 2^L) :
    detD B n ≤ 128 * L^3 := by
  have hd := dotD_cubic hl hw hn
  have ha : Series.rounds (B+2) ≤ L := (Series.rounds_spec _ _).mpr (by omega)
  have hs := sumD_cubic hl hw (by omega : 2 ≤ 2^L)
  rw [sumD, show Series.rounds 2 = 1 by decide, Nat.one_mul] at hs
  have h3 := Nat.pow_le_pow_right hl (by decide : 1 ≤ 3)
  rw [Nat.pow_one] at h3
  unfold detD negD subD
  omega

#print axioms det_spec
#print axioms stage_reciprocals
#print axioms detN_poly
#print axioms detD_cubic

end CCV.MixedCoefficients.Ports
