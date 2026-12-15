import CCV.MixedTail.Defs

namespace CCV.MixedTail
open Sharing SeriesDag MixedSeries MixedClear
open Series (rounds_cover)

@[simp] theorem scaleB_size (m L b p w : Nat) (a : Bus) (q k s : Nat) :
    (scaleB m L b p w a q k s).size = scaleN m L b p w := by
  simp only [scaleB, seqB, prod_size, pushB_size, scaleN]

@[simp] theorem coeffB_size (m L b p w : Nat) (a : Bus) (j t s : Nat) :
    (coeffB m L b p w a j t s).size = scaleN m L b p w := by
  unfold coeffB
  split <;> exact scaleB_size ..

@[simp] theorem denomB_size (m L b p w : Nat) (a : Bus) (s : Nat) :
    (denomB m L b p w a s).size = scaleN m L b p w := scaleB_size ..

variable {v : Trace} {ρ : Env} {s h m L b p w d q k j t : Nat} {a : Bus}

/-- The non-strict power bound includes the empty product, even for `d = 0`. -/
private theorem scale_bound (ha : U v ρ s h (width (L*m) b) a d)
    (hq : q ≤ p+3*L) (hk : k ≤ 2*(L*m)) : 2^q * d^k ≤ 2^scaleBits m L b p := by
  obtain ⟨f,_,rfl⟩ := ha
  rw [scaleBits, Nat.pow_add, Nat.pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hq)
    (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt (Words.val_lt ρ _ f)) k)
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) hk))

theorem scaleB_spec (ha : U v ρ s h (width (L*m) b) a d)
    (hq : q ≤ p+3*L) (hk : k ≤ 2*(L*m)) :
    Spec v s (scaleB m L b p w a q k) (scaleN m L b p w) (fun r =>
      U v ρ (s+scaleN m L b p w) (h+scaleD m L b p w) (temp m L b p w) r (2^q * d^k)) := by
  have hfit : 2^q * d^k < 2^temp m L b p w :=
    Nat.lt_of_le_of_lt (scale_bound ha hq hk)
      (Nat.pow_lt_pow_right (by decide) (by unfold temp; omega))
  have hprod : Words.natProd k (fun _ => d) < 2^temp m L b p w := by
    rw [Words.natProd_const]
    exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos q)) hfit
  have hw : width (L*m) b ≤ temp m L b p w := by unfold temp; omega
  dsimp only [scaleB, scaleN, scaleD]
  rw [← Nat.add_assoc s, ← Nat.add_assoc h]
  refine Spec.seq (prod_spec _ (f := fun _ => a) (g := fun _ => d) (fun _ _ => ha)
    (Nat.le_trans hk (rounds_cover _)) hw hprod) ?_
  rintro _ ⟨f,hf,he⟩
  apply (pushB_spec q hf).map
  intro r hr
  exact ⟨_,hr,by rw [Words.Wire.push_val, he, Words.natProd_const, Nat.mod_eq_of_lt hfit]⟩

private theorem unsigned_cast {n : Nat} (ha : U v ρ s h (n+1) a d) (hd : d < 2^n) :
    Z v ρ s h (n+1) a (d : Int) := by
  obtain ⟨f,hf,he⟩ := ha
  refine ⟨f,hf,?_⟩
  have hx := Words.val_eq_sval ρ (n+1) f
  rw [he, Nat.pow_succ] at hx
  have hs := (Words.fitsSigned_succ _ _).mp (Words.sval_fits ρ (n+1) f)
  omega

private theorem scaleB_signed (ha : U v ρ s h (width (L*m) b) a d)
    (hq : q ≤ p+3*L) (hk : k ≤ 2*(L*m)) :
    Spec v s (scaleB m L b p w a q k) (scaleN m L b p w) (fun r =>
      Z v ρ (s+scaleN m L b p w) (h+scaleD m L b p w) (temp m L b p w) r
        ((2^q * d^k : Nat) : Int)) := by
  apply (scaleB_spec (w := w) ha hq hk).map
  intro r hr
  exact unsigned_cast hr (Nat.lt_of_le_of_lt (scale_bound ha hq hk)
    (Nat.pow_lt_pow_right (by decide) (by omega)))

private theorem eight_pow (e : Nat) : 8^e = 2^(3*e) := by rw [Nat.pow_mul]

theorem coeffB_spec (ha : U v ρ s h (width (L*m) b) a d) :
    Spec v s (coeffB m L b p w a j t) (scaleN m L b p w) (fun r =>
      Z v ρ (s+scaleN m L b p w) (h+scaleD m L b p w) (temp m L b p w) r
        (coeff m L d p j t : Int)) := by
  unfold coeffB coeff
  split
  · rw [multiplier, eight_pow, ← Nat.pow_add]
    exact scaleB_signed ha (by omega) (Nat.sub_le _ _)
  · rw [base, eight_pow]
    exact scaleB_signed ha (by omega) (Nat.le_refl _)

theorem denomB_spec (ha : U v ρ s h (width (L*m) b) a d) :
    Spec v s (denomB m L b p w a) (scaleN m L b p w) (fun r =>
      U v ρ (s+scaleN m L b p w) (h+scaleD m L b p w) (temp m L b p w) r
        (2^p * base m L d)) := by
  rw [denomB, base, eight_pow, ← Nat.mul_assoc (2^p), ← Nat.pow_add]
  exact scaleB_spec ha (Nat.le_refl _) (Nat.le_refl _)

#print axioms scaleB_size
#print axioms coeffB_size
#print axioms denomB_size
#print axioms scaleB_spec
#print axioms coeffB_spec
#print axioms denomB_spec

end CCV.MixedTail
