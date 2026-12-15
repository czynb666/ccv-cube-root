import CCV.Defect.Range

namespace CCV.Defect

/-- With a fixed binary point `F`, all exponent and significand threshold
comparisons are on natural numbers of at most `F+j+1` bits. -/
def ChopTests (B j F : Nat) (x : Rat) : Prop :=
  ∃ n : Nat, 0 < n ∧ n < 2^(F+j+1) ∧ x * (2 : Rat)^F = n ∧
    (∀ e : Int, -(j : Int) ≤ e → e ≤ j →
      (e ≤ sigExp x ↔ 2^(e + F).toNat ≤ n) ∧ 2^(e + F).toNat < 2^(F+j+1)) ∧
    ∀ r : Nat, r < 2^B →
      let t := (sigExp x + F - ((B-1 : Nat) : Int)).toNat
      (r ≤ sigMant B x ↔ r*2^t ≤ n) ∧ r*2^t < 2^(F+j+1)

variable {x u : Rat} {B j F n a L : Nat}

private theorem scaled_iff (hn : x * (2 : Rat)^F = n) (ha : u * (2 : Rat)^F = a) :
    u ≤ x ↔ a ≤ n := by
  rw [← Rat.natCast_le_natCast, ← hn, ← ha]
  have hp : (0 : Rat) < 2^F := Rat.pow_pos (by decide)
  exact ⟨fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hp),
    fun h => Rat.le_of_mul_le_mul_right h hp⟩

private theorem pow_add_rat (i k : Nat) :
    (2 : Rat)^(i+k) = (2 : Rat)^i * (2 : Rat)^k := by
  rw [← sigPow_nat, ← sigPow_nat, ← sigPow_nat, Int.natCast_add, sigPow_add]

theorem InRange.chop (h : InRange j x) (hb : 1 ≤ B) (hf : B-1+j ≤ F)
    (hn : x * (2 : Rat)^F = n) : ChopTests B j F x := by
  have hn0 := Rat.mul_pos h.pos (Rat.pow_pos (n := F) (by decide : (0 : Rat) < 2))
  rw [hn] at hn0
  refine ⟨n, Rat.natCast_pos.mp hn0, ?_, hn, ?_, ?_⟩
  · have hu : n ≤ 2^(F+j) := by
      rw [← Rat.natCast_le_natCast, Rat.natCast_pow, Rat.natCast_ofNat, ← hn,
        pow_add_rat, Rat.mul_comm x]
      exact Rat.mul_le_mul_of_nonneg_left h.2 (Rat.pow_nonneg (by decide))
    exact Nat.lt_of_le_of_lt hu (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  · intro e he he'
    have hpow : sigPow e * (2 : Rat)^F = ((2^(e+F).toNat : Nat) : Rat) := by
      rw [Rat.natCast_pow, Rat.natCast_ofNat, ← sigPow_nat, ← sigPow_nat, ← sigPow_add,
        Int.toNat_of_nonneg (show 0 ≤ e+F by omega)]
    exact ⟨(sigExp_ge_iff h.pos e).trans (scaled_iff hn hpow),
      Nat.pow_lt_pow_right (by decide) (by omega)⟩
  · intro r hr
    obtain ⟨lo, hi⟩ := sigExp_bounds h.1 h.2
    let t := (sigExp x + F - ((B-1 : Nat) : Int)).toNat
    have ht : (t : Int) = (sigExp x + F) + -((B-1 : Nat) : Int) := by omega
    have hw : B + t ≤ F+j+1 := by omega
    have he : (r : Rat) * sigUnit B x * (2 : Rat)^F = ((r * 2^t : Nat) : Rat) := by
      rw [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat, ← sigPow_nat t, ht,
        sigPow_add, sigPow_add, sigPow_neg_nat, sigPow_nat, sigUnit, tau,
        Rat.div_def, Rat.div_def, Rat.one_mul]
      grind
    refine ⟨(sigMant_ge_iff B h.pos r).trans (scaled_iff hn he), ?_⟩
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hr (Nat.two_pow_pos t))
      (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hw)

private theorem numerator (hx : 0 < x) (hd : x.den ∣ 2^L) : ∃ a : Nat, x * (2 : Rat)^L = a := by
  obtain ⟨k, hk⟩ := hd
  have e := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div, Rat.intCast_natCast] at e
  have hx' : x * (x.den : Rat) = (x.num : Rat) :=
    (congrArg (· * (x.den : Rat)) e.symm).trans
      (Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr x.den_pos)))
  have hp : (2 : Rat)^L = (x.den : Rat) * (k : Rat) := by
    simpa only [Rat.natCast_pow, Rat.natCast_ofNat, Rat.natCast_mul] using
      congrArg (fun a : Nat => (a : Rat)) hk
  refine ⟨x.num.toNat*k, ?_⟩
  rw [hp, ← Rat.mul_assoc, hx', Rat.natCast_mul, ← Rat.intCast_natCast x.num.toNat,
    Int.toNat_of_nonneg (Rat.num_nonneg.mpr (Rat.le_of_lt hx))]

/-- The interface to a dyadic series implementation is a denominator divisibility
statement about the polynomial value, independent of the rounding algorithm. -/
theorem product_chop {G : Net} {P : Values → Values} {m v : Nat} (hg : Ordered G m)
    (hp : Pointwise G m B P) (hb : 1 ≤ B) (hu : tau B ≤ 1/32) (hv : v < m)
    (hd : (P (weights G B (run G B P j)) v).den ∣ 2^L) :
    ChopTests B (j+1) (B-1+(j+1)+L) (productAt G B P (run G B P j) v) := by
  have pos := run_pos hg hp hb hu j
  obtain ⟨s, hs⟩ := hp _ (fun _ hi => weights_range hg pos B hi)
  obtain ⟨a, _, _, ha⟩ := (run_stored hg hp hb hu j hv).align
  obtain ⟨b, he⟩ := numerator ((hs v hv).2.poly_pos hu) hd
  apply (product_window hg hp hb hu j hv).chop hb (Nat.le_add_right _ _) (n := a*b*2)
  change run G B P j v * P (weights G B (run G B P j)) v * _ = _
  rw [show B-1+(j+1)+L = (B-1+j+L)+1 by omega, Rat.pow_succ, pow_add_rat,
    Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_ofNat, ← ha, ← he]
  grind

#print axioms InRange.chop
#print axioms product_chop

end CCV.Defect
