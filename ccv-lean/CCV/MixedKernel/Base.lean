import CCV.MixedCoefficients.PortGrid

namespace CCV.MixedKernel
open CCV.Sharing CCV.MixedCoefficients CCV.MixedCoefficients.Ports CCV.MixedClear CCV.MixedSeries
open CCV.SeriesDag

variable {v : Trace} {ρ : Env} {s d s' d' B n N D b c L : Nat}

theorem advance {p : Matrix n} {P : FMat n} (hp : MatrixAt v ρ s d B p P)
    (hs : s ≤ s') (hd : d ≤ d') : MatrixAt v ρ s' d' B p P :=
  ⟨hp.a.mono hs hd, fun i => (hp.z i).mono hs hd⟩

/-- Every live lane has a finite index. No gate is read at a padding index. -/
def lanesB (n N : Nat) (f : Fin n → Build Port) : Build (Fin n → Port) :=
  seqB (parB n N fun i => if h : i < n then f ⟨i,h⟩
    else pureB ⟨fun _ => 0,fun _ => 0⟩) fun a => pureB (fun i => a i.val)

@[simp] theorem lanes_size (n N : Nat) (f : Fin n → Build Port) (s : Nat) :
    (lanesB n N f s).size = n*N := rfl

theorem lanes_spec {f : Fin n → Build Port} {x : Fin n → Fraction}
    (h : ∀ (i : Fin n) (l : Nat), s ≤ l → Spec v l (f i) N (fun a =>
      Entry v ρ (l+N) (d+D) B a (x i))) :
    Spec v s (lanesB n N f) (n*N) (fun a => ∀ i,
      Entry v ρ (s+n*N) (d+D) B (a i) (x i)) := by
  let P := fun i (a : Port) => ∀ hi : i < n, Entry v ρ (s+n*N) (d+D) B a (x ⟨i,hi⟩)
  refine Spec.seq (m := 0) (Spec.par P ?_) (fun a ha => Spec.pure (fun i => ha i.val i.isLt i.isLt))
  intro i hi
  simp only [dite_eq_left hi]
  apply (h ⟨i,hi⟩ _ (Nat.le_add_right ..)).map
  exact fun _ ha _ => ha.mono (Mantissa.end_lane hi s N) (Nat.le_refl _)

def minusB (B : Nat) (zero a t : Port) := seqB (negB B zero t) (plusB B a)
def minusN (B : Nat) := negN B + plusN B
def minusD (B : Nat) := negD B + plusD B

@[simp] theorem neg_size (B : Nat) (zero a : Port) (s : Nat) :
    (negB B zero a s).size = negN B := by
  simp only [negB, seqB, subB_size, pureB, Nat.add_zero, negN]

@[simp] theorem minus_size (B : Nat) (zero a t : Port) (s : Nat) :
    (minusB B zero a t s).size = minusN B := by
  simp only [minusB, seqB, neg_size, plus_size, minusN]

theorem minus_spec {zero a t : Port} {x y : Fraction} {r q : Rat}
    (hz : Entry v ρ s d B zero fzero) (ha : Entry v ρ s d B a x) (ht : Entry v ρ s d B t y)
    (gx : Good b x r) (gy : Good c y q) (hw : b+c+1 ≤ B) :
    Spec v s (minusB B zero a t) (minusN B) (fun o =>
      Entry v ρ (s+minusN B) (d+minusD B) B o (fsub x y)) := by
  have gy' := gy.mono (by omega : c ≤ B)
  rw [minusN, minusD, ← Nat.add_assoc s, ← Nat.add_assoc d]
  refine Spec.seq (neg_spec hz ht gy'.small) ?_
  exact fun _ h => plus_spec (ha.mono (Nat.le_add_right ..) (Nat.le_add_right ..)) h
    (gx.mono (by omega : b ≤ B)).small gy'.neg.small ((gx.add gy.neg).mono hw).small

theorem negN_poly {B : Nat → Nat} (hb : Poly B) : Poly (fun i => negN (B i)) := by
  have hw := hb.add (Poly.const 2)
  exact hw.minus (rounds_short hw)

theorem minusN_poly {B : Nat → Nat} (hb : Poly B) : Poly (fun i => minusN (B i)) :=
  (negN_poly hb).add (plusN_poly hb)

theorem negD_bound (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) : negD B ≤ 10*L^3 := by
  have hh := (Series.rounds_spec (B+2) L).mpr (by omega)
  have he : L ≤ L^3 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hl (by decide : 1 ≤ 3)
  unfold negD subD
  omega

theorem mulD_bound (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) : mulD B ≤ 30*L^3 := by
  have h := zdotD_quadratic (W := B+2) (n := 1) hl
    ((Series.rounds_spec _ _).mpr (by rw [show Series.rounds 1 = 0 by decide]; omega))
    (by rw [show Series.rounds 1 = 0 by decide]; omega)
  have he := Nat.pow_le_pow_right hl (by decide : 2 ≤ 3)
  unfold mulD
  omega

theorem plusD_bound (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) : plusD B ≤ 30*L^3 := by
  have h := mulD_bound hl hw
  have h' := zdotD_quadratic (W := B+2) (n := 2) hl
    ((Series.rounds_spec _ _).mpr (by rw [show Series.rounds 2 = 1 by decide]; exact hw))
    (by rw [show Series.rounds 2 = 1 by decide]; omega)
  have he := Nat.pow_le_pow_right hl (by decide : 2 ≤ 3)
  unfold mulD at h
  unfold plusD
  omega

theorem minusD_bound (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) : minusD B ≤ 40*L^3 := by
  have := negD_bound hl hw
  have := plusD_bound hl hw
  unfold minusD
  omega

#print axioms lanes_spec
#print axioms minus_spec
#print axioms minusN_poly
#print axioms minusD_bound

end CCV.MixedKernel
