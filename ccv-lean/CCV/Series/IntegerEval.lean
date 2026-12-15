import CCV.Series.IntegerRows

namespace CCV.Series

variable {B m k i l : Nat} {g : Nat → Row} {q : Seq}

def outputScale (B m : Nat) := B*3 + B*B*m

/-- Multiplication by 8^(-k) costs three fractional bits per order.
The numerator itself need only be shifted up to the common scale. -/
def isubst (B m : Nat) (x : IVec) : IVec :=
  fun k => x k * radix (outputScale B m - (k*3 + k*B*m))

def ievaluate (B m : Nat) (g : Nat → Row) (w : IVec) : IVec :=
  let c := itable B m g w B
  fun i => isum (B+1) (isubst B m (c i))

def fromCodes (B : Nat) (w : IVec) : Seq := fun i => decode B (w i)

theorem codes_quantized (B m : Nat) (g : Nat → Row) (w : IVec) :
    Quantized B m g (fromCodes B w) := fun i _ _ _ _ => grid_iff.mpr ⟨w i, rfl⟩

theorem codes_inverse (B : Nat) (w : IVec) : weightCodes B (fromCodes B w) = w := by
  funext i
  apply encode_of_cast
  rw [fromCodes, decode, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide)))]

private theorem eighth_encode (k : Nat) : encode (k*3) ((1/8:Rat)^k) = 1 := by
  have h : Grid 3 (1/8:Rat) := by unfold Grid; decide +kernel
  have e : encode 3 (1/8:Rat) = 1 := by apply encode_of_cast; decide +kernel
  induction k with
  | zero => rw [Rat.pow_zero, encode_one]; rfl
  | succ k ih =>
    rw [Nat.succ_mul, Rat.pow_succ, (grid_pow h k).encode_mul h, ih, e, Int.mul_one]

theorem subst_scale_le (m : Nat) (hk : k ≤ B) : k*3 + k*B*m ≤ outputScale B m :=
  Nat.add_le_add (Nat.mul_le_mul_right _ hk)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk))

theorem isubst_exact (ht : Topo m g) (hq : Quantized B m g q) (hi : i < m) (hk : k ≤ B) :
    isubst B m (itable B m g (weightCodes B q) B i) k =
      encode (outputScale B m) (substTerms (parallel B m g q i) k) := by
  have h : Grid 3 (1/8:Rat) := by unfold Grid; decide +kernel
  rw [(subst_term_grid ht hq hi hk).align_to (subst_scale_le m hk), substTerms,
    (grid_pow h k).encode_mul (column_grid ht hq hi hk), eighth_encode, Int.one_mul,
    isubst, itable_exact ht hq (Nat.le_refl B) i hi k hk]

theorem isubst_prefix_exact (ht : Topo m g) (hq : Quantized B m g q) (hi : i < m)
    (hl : l ≤ B+1) :
    isum l (isubst B m (itable B m g (weightCodes B q) B i)) =
      encode (outputScale B m) (rs l (substTerms (parallel B m g q i))) := by
  apply encode_rs
  · intro k hk
    have h : k ≤ B := by omega
    exact (subst_term_grid ht hq hi h).mono (subst_scale_le m h)
  · exact fun k hk => isubst_exact ht hq hi (by omega)

theorem integer_eval (ht : Topo m g) (hq : Quantized B m g q) (hi : i < m) :
    decode (outputScale B m) (ievaluate B m g (weightCodes B q) i) = evaluate B m g q i := by
  have e : ievaluate B m g (weightCodes B q) i = encode (outputScale B m) (evaluate B m g q i) :=
    isubst_prefix_exact ht hq hi (Nat.le_refl _)
  rw [e]
  exact (evaluate_grid ht hq hi).decode_encode

/-- End-to-end comparison with any independent finite row table for the given input integers. -/
theorem integer_rows (ht : Topo m g) {w : IVec} {c : Mat}
    (hc : Rows B m g (fromCodes B w) c) (hi : i < m) :
    (∀ k, k ≤ B → decode (k*B*m) (itable B m g w B i k) = c i k) ∧
    decode (outputScale B m) (ievaluate B m g w i) = poly B (c i) := by
  have hq := codes_quantized B m g w
  constructor
  · intro k hk
    have h := integer_coeff ht hq hi hk
    rw [codes_inverse] at h
    exact h.trans (parallel_agree ht hc hi k hk)
  · have h := integer_eval ht hq hi
    rw [codes_inverse] at h
    exact h.trans (evaluate_eq ht hc hi)

#print axioms isubst_exact
#print axioms isubst_prefix_exact
#print axioms integer_eval
#print axioms integer_rows

end CCV.Series
