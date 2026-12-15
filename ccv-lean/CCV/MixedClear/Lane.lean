import CCV.MixedClear.Product

namespace CCV.MixedClear
open Sharing Series SeriesDag MixedSeries MixedBridge

/-- The first leaf is the quotient, followed by the required copies of the
    common denominator. An inactive index repeats the scale's zero sign bit. -/
def laneB (m n b : Nat) : Lane := fun i t z p =>
  let W := width n b
  seqB (lowB W (b+2) p.den) fun den =>
  seqB (divideB W z den) fun q =>
  seqB (prodB W (rounds (2*n+2)) W (weight m i - t - 1 + 1)
    (fun j => if j = 0 then q else z)) fun x =>
  sMulWordB (rounds (2*W)) W (signWire (b+2) 0 p.num)
    (if t < weight m i then x else fun _ => x (W-1))

def laneN (n b : Nat) :=
  let W := width n b
  lowN W + (divideN W + (prodN W (rounds (2*n+2)) + sMulWordN (rounds (2*W)) W))

def laneD (n b : Nat) :=
  let W := width n b
  lowD + divideD W + prodD W (rounds (2*n+2)) + timesD (rounds (2*W))

@[simp] theorem lane_size (m n b i t : Nat) (z : Bus) (p : Port) (s : Nat) :
    (laneB m n b i t z p s).size = laneN n b := by
  simp only [laneB, seqB, lowB_size, divideB_size, prod_size, sMulWordB_size, laneN]

variable {v : Trace} {ρ : Env} {s d w n b c k a : Nat} {x q z : Bus}

private theorem lane_div (hz : U v ρ s d w z c) (hx : U v ρ s d w x a) (ha : 0 < a) :
    Spec v s (divideB w z x) (divideN w) (fun r =>
      U v ρ (s+divideN w) (d+divideD w) w r (c/a)) := by
  obtain ⟨f,hf,rfl⟩ := hz
  obtain ⟨g,hg,rfl⟩ := hx
  exact (divideB_spec hf hg).map fun _ hr => ⟨_,hr,Words.Bits.divide_val ρ f ha⟩

private theorem lane_factors (a c k : Nat) :
    Words.natProd (k+1) (fun j => if j = 0 then a else c) = a * c^k := by
  induction k with
  | zero => simp [Words.natProd_succ, Words.natProd_zero]
  | succ k ih =>
    rw [Words.natProd_succ, ih, ite_eq_right (Nat.succ_ne_zero _), Nat.mul_assoc, Nat.pow_succ]

/-- The high bit is known zero even at the endpoint `a = 2^w`. -/
private theorem lane_signed (h : U v ρ s d (w+2) x a) (ha : a ≤ 2^w) :
    Z v ρ s d (w+2) x (a : Int) ∧ Z v ρ s d (w+2) (fun _ => x (w+1)) 0 := by
  obtain ⟨f,hf,he⟩ := h
  rw [Words.val] at he
  have h0 : (f (w+1)).eval ρ = false := by
    cases hbit : (f (w+1)).eval ρ with
    | false => rfl
    | true =>
      rw [hbit, Bool.toNat_true, Nat.mul_one, Nat.pow_succ] at he
      have := Nat.two_pow_pos w
      omega
  rw [h0, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at he
  constructor
  · exact ⟨f,hf,by simp [Words.sval,h0,he]⟩
  · refine ⟨_,?_,sval_literal ρ (alu_fits (Nat.succ_pos _) (signed_zero (w+2)))⟩
    intro j _
    have hj := hf (w+1) (Nat.lt_succ_self _)
    refine ⟨hj.lt,hj.eval.trans ?_,hj.depth⟩
    simp [h0,Words.Expr.eval]

private theorem lane_scale (hq : U v ρ s d (width n b) q (c/a))
    (hz : U v ρ s d (width n b) z c) (hc : c ≤ 2^denBits n b) (hk : k ≤ 2*n+1) :
    let W := width n b
    let T := rounds (2*n+2)
    Spec v s (prodB W T W (k+1) (fun j => if j = 0 then q else z)) (prodN W T) (fun x =>
      Z v ρ (s+prodN W T) (d+prodD W T) W x ((c/a * c^k : Nat) : Int) ∧
      Z v ρ (s+prodN W T) (d+prodD W T) W (fun _ => x (W-1)) 0) := by
  let g := fun j : Nat => if j = 0 then c/a else c
  have hf (j : Nat) (_ : j < k+1) : U v ρ s d (width n b) (if j = 0 then q else z) (g j) := by
    unfold g
    split
    · exact hq
    · exact hz
  have hb : Words.natProd (k+1) g ≤ 2^bits n b := by
    have hleaf (j : Nat) (_ : j < k+1) : g j ≤ 2^denBits n b := by
      unfold g
      split
      · exact Nat.le_trans (Nat.div_le_self c a) hc
      · exact hc
    refine Nat.le_trans (prod_bound hleaf) (Nat.pow_le_pow_right (by decide)
      (Nat.le_trans ?_ (coef_le_bits n b)))
    rw [Nat.mul_succ, coefBits]
    have := Nat.mul_le_mul_left (denBits n b) hk
    omega
  have hfit : Words.natProd (k+1) g < 2^width n b :=
    Nat.lt_of_le_of_lt hb (Nat.pow_lt_pow_right (by decide) (by unfold width; omega))
  have ht := Nat.le_trans (show k+1 ≤ 2*n+2 by omega) (rounds_cover (2*n+2))
  apply (prod_spec _ hf ht (Nat.le_refl _) hfit).map
  intro r hr
  rw [← lane_factors]
  exact lane_signed hr hb

private theorem lane_mul {r : Fraction} {e t : Nat} (hw : 0 < w)
    (hx : Z v ρ s d w x r.num)
    (hq : Z v ρ s d w q ((c/r.den * c^(e-t-1) : Nat) : Int) ∧
      Z v ρ s d w (fun _ => q (w-1)) 0)
    (hc : Signed w (MixedSeries.clear c e t r)) :
    let H := rounds (2*w)
    Spec v s (sMulWordB H w x (if t < e then q else fun _ => q (w-1))) (sMulWordN H w)
      (fun y => Z v ρ (s+sMulWordN H w) (d+timesD H) w y (MixedSeries.clear c e t r)) := by
  have hm : Z v ρ s d w (if t < e then q else fun _ => q (w-1))
      (if t < e then ((c/r.den * c^(e-t-1) : Nat) : Int) else 0) := by
    split
    · exact hq.1
    · exact hq.2
  obtain ⟨f,hf,ef⟩ := hx
  obtain ⟨g,hg,eg⟩ := hm
  apply (sMulWordB_spec (rounds (2*w)) hf hg).map
  intro y hy
  refine Z.narrow (U := 2*w) ⟨_,hy,?_⟩ hw (by omega) hc
  rw [Words.sval_sMulWord ρ (rounds_cover (2*w)), ef, eg, MixedSeries.clear]
  split <;> simp

theorem lane_spec (m n b : Nat) : LaneSpec m n b (laneB m n b) (laneN n b) (laneD n b) := by
  intro v ρ s d i t c z p a hi ha hc hz hp
  let W := width n b
  have hw : b+2 ≤ W := input_le_width n b
  have hk : weight m i - t - 1 ≤ 2*n+1 := by have := weight_bound m i; omega
  have hs : Signed W (MixedSeries.clear c (weight m i) t a) :=
    MixedDag.port_signed (Nat.le_trans (clear_bound ha hc hi)
      (Nat.pow_le_pow_right (by decide) (coef_le_bits n b)))
  obtain ⟨f,hf,he⟩ := hp.den
  dsimp only [laneB, laneN, laneD]
  refine Spec.seq (lowB_spec W hf) ?_
  intro den hden
  have hd : U v ρ (s+lowN W) (d+lowD) W den a.den :=
    ⟨_,hden,by rw [Words.Wire.low_val, Nat.min_eq_left hw, he]⟩
  have hz' := hz.mono (Nat.le_add_right s (lowN W)) (Nat.le_add_right d lowD)
  refine Spec.seq (lane_div hz' hd hp.pos) ?_
  intro q hq
  refine Spec.seq (lane_scale hq (hz'.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hc hk) ?_
  intro x hx
  have hn := MixedDag.widen_spec hp.num (Nat.succ_pos _) hw
  apply (lane_mul (show 0 < W by omega) (hn.mono (by omega) (by omega)) hx hs).map
  intro r hr
  simpa only [Nat.add_assoc] using hr

#print axioms lane_size
#print axioms lane_spec

end CCV.MixedClear
