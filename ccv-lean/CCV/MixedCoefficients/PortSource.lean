import CCV.MixedCoefficients.Ports

namespace CCV.MixedCoefficients.Ports
open CCV.Sharing CCV.MixedClear CCV.MixedSeries CCV.MixedBridge CCV.SeriesDag
open CCV.Series (rounds)

variable {v : Trace} {ρ : Env} {s d B j : Nat} {a c : Port} {x y : Fraction}

/-- Inputs for `0/1` and `1/1` are literals; no other fractions are supplied. -/
def unitB (B : Nat) (bit : Bool) :=
  pairB (zlitB (B+2) bit.toNat) (zlitB (B+2) 1)

theorem unit_spec (B : Nat) (bit : Bool) :
    Spec v s (unitB B bit) ((B+2)+(B+2)) (fun o =>
      Entry v ρ (s+((B+2)+(B+2))) d B o (if bit then fone else fzero)) := by
  have one := MixedDag.port_signed (t := 1) (Nat.two_pow_pos B)
  have zero := signed_zero (B+2)
  cases bit
  · exact pair_spec (D := 0) (E := 0) (x := fzero) Nat.zero_lt_one
      (zlit_spec (Nat.succ_pos _) zero) (zlit_spec (Nat.succ_pos _) one)
  · exact pair_spec (D := 0) (E := 0) (x := fone) Nat.zero_lt_one
      (zlit_spec (Nat.succ_pos _) one) (zlit_spec (Nat.succ_pos _) one)

def powerB (B j : Nat) (bit : Bool) :=
  seqB (scalePowerB j bit) (lowB (B+2) (4*j+1))
def powerN (B j : Nat) := scalePowerN j + lowN (B+2)
def powerD (j : Nat) := scalePowerD j + lowD

theorem power_spec (bit : Bool) (hj : 4*j ≤ B) :
    Spec v s (powerB B j bit) (powerN B j) (fun o =>
      Z v ρ (s+powerN B j) (d+powerD j) (B+2) o (((8+bit.toNat)^j : Nat) : Int)) := by
  rw [powerN, ← Nat.add_assoc s]
  refine Spec.seq (scalePowerB_spec (ρ := ρ) j bit) ?_
  intro p hp
  apply (lowB_spec (B+2) hp).map
  intro o ho
  have he : (8+bit.toNat)^j ≤ 2^B := by
    have hb : 8+bit.toNat ≤ 2^4 := by cases bit <;> decide
    have h := Nat.pow_le_pow_left hb j
    rw [← Nat.pow_mul] at h
    exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) hj)
  apply signed _ he
  refine ⟨_, ho.mono (Nat.le_refl _) (Nat.le_add_left _ d), ?_⟩
  rw [Words.Wire.low_val, Nat.min_eq_left (by omega), Words.val_scalePower]

/-- Two independent product trees, for 9^j and 8^j. -/
def scaleB (B j : Nat) := pairB (powerB B j true) (powerB B j false)
def scaleN (B j : Nat) := powerN B j + powerN B j
def scaleD (j : Nat) := powerD j + powerD j

@[simp] theorem scale_size (B j s : Nat) : (scaleB B j s).size = scaleN B j := by
  simp only [scaleB, pairB, powerB, seqB, pureB, scalePowerB_size, lowB_size,
    Nat.add_zero, scaleN, powerN]

theorem scale_spec (hj : 4*j ≤ B) :
    Spec v s (scaleB B j) (scaleN B j) (fun p =>
      Entry v ρ (s+scaleN B j) (d+scaleD j) B p (fscale j)) :=
  pair_spec (good_scale j).rep.1 (power_spec true hj) (power_spec false hj)

theorem scaleN_poly {B j : Nat → Nat} (hb : Poly B) (hj : Poly j) :
    Poly (fun i => scaleN (B i) (j i)) := by
  have h := hj.scale.add (hb.add (Poly.const 2)).resized
  exact h.add h

/-- Negation changes only the signed bus, so the denominator remains shared. -/
def negB (B : Nat) (zero a : Port) : Build Port :=
  seqB (subB (rounds (B+2)) (B+2) zero.num a.num) fun u => pureB ⟨u,a.den⟩
def negN (B : Nat) := subN (rounds (B+2)) (B+2)
def negD (B : Nat) := subD (rounds (B+2))

theorem neg_spec {zero : Port} (hz : Entry v ρ s d B zero fzero)
    (ha : Entry v ρ s d B a x) (hx : ShortEntry B x) :
    Spec v s (negB B zero a) (negN B) (fun p =>
      Entry v ρ (s+negN B) (d+negD B) B p (fneg x)) := by
  have h : Series.Signed (B+2) (fzero.num - x.num) := by
    apply MixedDag.port_signed
    simpa only [fzero, Int.zero_sub, Int.natAbs_neg] using hx.1
  refine Spec.seq (m := 0) (alu.sub (Nat.succ_pos _) hz.num ha.num h) ?_
  intro u hu
  simp only [fzero, Int.zero_sub] at hu
  exact Spec.pure ⟨hu, ha.den.mono (Nat.le_add_right ..) (Nat.le_add_right ..), ha.pos⟩

def selectB (B flag : Nat) (a c : Port) :=
  pairB (chooseB (B+2) flag a.num c.num) (chooseB (B+2) flag a.den c.den)

theorem select_spec {flag : Nat} {bit : Bool} (hf : Bit v ρ s d flag (.lit bit))
    (ha : Entry v ρ s d B a x) (hc : Entry v ρ s d B c y)
    (hx : ShortEntry B x) (hy : ShortEntry B y) :
    let n := chooseN (B+2)
    Spec v s (selectB B flag a c) (n+n) (fun p =>
      Entry v ρ (s+(n+n)) (d+(chooseD+chooseD)) B p (if bit then x else y)) := by
  intro n
  have hs := Nat.le_add_right s n
  have hu := alu.choose hf ha.num hc.num
  have hw := alu.choose (hf.mono hs (Nat.le_refl _))
    ((signed ha.den hx.2).mono hs (Nat.le_refl _)) ((signed hc.den hy.2).mono hs (Nat.le_refl _))
  cases bit
  · exact pair_spec (x := y) hc.pos hu hw
  · exact pair_spec (x := x) ha.pos hu hw

#print axioms unit_spec
#print axioms scale_spec
#print axioms scaleN_poly
#print axioms neg_spec
#print axioms select_spec

end CCV.MixedCoefficients.Ports
