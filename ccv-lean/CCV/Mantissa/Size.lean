import CCV.Mantissa.Depth

namespace CCV.Mantissa
open Words Words.Bits Sharing Replay Defect

variable {m B h j c : Nat → Nat}

theorem bits_poly (hm : Poly m) (hh : Poly h) : Poly (fun i => bits (m i) (h i)) := by
  have hd := ((Poly.const 8).add hm).add hh
  exact (Poly.const 40).mul (hd.sub (fun _ => 1)).bits.poly

theorem factorWidth_poly (hm : Poly m) (hb : Poly B) : Poly (fun i => factorWidth (B i) (m i)) :=
  ((hb.mul (Poly.const 3)).add ((hb.mul hb).mul hm)).add (Poly.const 1)

theorem weightsN_poly (hm : Poly m) (hb : Poly B) (hj : Poly j) :
    Poly (fun i => weightsN (m i) (B i) (j i)) := by
  have hw := hb.add hj.twice
  exact (hm.mul (alignN_poly hb hj)).add (hb.resized.add (hm.mul (thetaN_poly hw hb)))

theorem advanceN_poly (hm : Poly m) (hb : Poly B) (hj : Poly j) :
    Poly (fun i => advanceN (m i) (B i) (j i)) := by
  have hw := factorWidth_poly hm hb
  exact hw.resized.add (hm.mul (updateN_poly hb hw hj))

theorem testN_poly (hm : Poly m) (hb : Poly B) (hj : Poly j) :
    Poly (fun i => testN (m i) (B i) (j i)) := by
  have hw := hb.add hj.twice
  exact (hm.mul (alignN_poly hb hj)).add (hw.resized.add (hm.mul (hw.bits.prefix 5).slots))

/-- For bounding a sum only; this index does not occur in the circuit. -/
private def largest (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => let k := largest f n; if f k ≤ f (n+1) then n+1 else k

private theorem largest_spec (f : Nat → Nat) (n : Nat) :
    largest f n ≤ n ∧ ∀ i, i ≤ n → f i ≤ f (largest f n) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,fun i hi => by rw [Nat.eq_zero_of_le_zero hi]; exact Nat.le_refl _⟩
  | succ n ih =>
    rw [largest]
    split
    · next h =>
      refine ⟨Nat.le_refl _,fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hl
      · exact Nat.le_refl _
      · exact Nat.le_trans (ih.2 i (Nat.le_of_lt_succ hl)) h
    · next h =>
      refine ⟨Nat.le_succ_of_le ih.1,fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hl
      · exact Nat.le_of_lt (Nat.lt_of_not_le h)
      · exact ih.2 i (Nat.le_of_lt_succ hl)

theorem bankN_poly (hm : Poly m) (hb : Poly B) (hc : Poly c) (hh : Poly h) :
    Poly (fun i => bankN (m i) (B i) (c i) (h i)) := by
  let f := fun i => roundN (m i) (B i) (c i)
  let k := fun i => largest (f i) (h i)
  have hk : Poly k := hh.of_le (fun i => (largest_spec (f i) (h i)).1)
  have hr : Poly (fun i => f i (k i)) :=
    (weightsN_poly hm hb hk).add (hc.add (advanceN_poly hm hb hk))
  have hs : Poly (fun i => startN (B i)) := hb.resized.add (Poly.const (zeroN (expWidth 0) + 0))
  apply (hs.add (hh.mul hr)).of_le
  intro i
  exact accumulate_le (fun _ hj => (largest_spec (f i) (h i)).2 _ (Nat.le_of_lt hj))

theorem circuitN_poly (hm : Poly m) (hh : Poly h) (hc : Poly c) :
    Poly (fun i => circuitN (m i) (h i) (c i)) := by
  have hb := bits_poly hm hh
  exact (bankN_poly hm hb hc hh).add (testN_poly hm hb hh)

theorem circuitD_polylog (hm : Poly m) (hh : Poly h) :
    ∃ k, ∀ i depth, circuitD (m i) (h i) depth ≤ h i*depth + (h i+1)*(k*sizeBits i ^ 3) := by
  have hd : Poly (fun i => D (m i) (h i)) := ((Poly.const 8).add hm).add hh
  obtain ⟨k,hk⟩ := hd.bits.bits
  refine ⟨1184 * (16*k)^3,fun i d => Nat.le_trans (circuitD_cubic _ _ _) ?_⟩
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  rw [Nat.mul_assoc 1184, ← Nat.mul_pow, Nat.mul_assoc 16]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (hk i)) _)

/-- The actual allocated DAG, including input gates. -/
theorem compiled_poly {G : Nat → Net} {xs : Nat → List Bool} {emit : Nat → Engine}
    {base depth : Nat → Nat} (hm : Poly m) (hh : Poly h) (hc : Poly c) (hb : Poly base)
    (hg : ∀ i, Ordered (G i) (m i)) (hw : ∀ i, Half (G i) (m i))
    (hp : ∀ i, SeriesBlock (xs i) (base i) (G i) (m i) (bits (m i) (h i)) (emit i) (c i) (depth i)) :
    Poly (fun i => (fromInputs (base i) (circuitB (G i) (m i) (h i) (emit i))).size) := by
  apply (hb.add (circuitN_poly hm hh hc)).of_le
  intro i
  exact Nat.le_of_eq (compile_circuit (hg i) (hw i) (hp i)).1.size

#print axioms weightsN_poly
#print axioms advanceN_poly
#print axioms circuitN_poly
#print axioms circuitD_polylog
#print axioms compiled_poly

end CCV.Mantissa
