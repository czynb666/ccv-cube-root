import CCV.Series.IntegerMatrix

namespace CCV.Series

variable {B m n k i a l : Nat} {g : Nat → Row} {q : Seq} {C : IMat}

def iconv (C : IMat) (a i n : Nat) : IVec := fun l => C a (l+1) * C i (n-l)

def irhs (B m : Nat) (g : Nat → Row) (C : IMat) (n : Nat) : IVec :=
  let unit := radix ((n+1)*B*m)
  fun i => match g i with
  | .plus => if n = 0 then unit else 0
  | .minus => (-1:Int)^(n+1) * unit
  | .inv a => -isum n (iconv C a i n)
  | .avg _ _ => 0

def idot (B m : Nat) (g : Nat → Row) (S C : IMat) (n i : Nat) : IVec :=
  fun j => S i j * irhs B m g C n j

/-- Only the final dot product of an order is divided; its low bits are proved zero. -/
def ifill (B m : Nat) (g : Nat → Row) (S : IMat) : Nat → IMat
  | 0 => fun _ k => if k = 0 then 1 else 0
  | n+1 =>
    let old := ifill B m g S n
    let next := fun i => isum m (idot B m g S old n i) / radix (2^rounds m*B)
    fun i k => if k = n+1 then next i else old i k

def itable (B m : Nat) (g : Nat → Row) (w : IVec) : Nat → IMat :=
  ifill B m g (igeom B m g w)

def StoredOrders (B m n : Nat) (g : Nat → Row) (q : Seq) (C : IMat) : Prop :=
  ∀ i, i < m → ∀ k, k ≤ n → C i k = encode (k*B*m) (parallel n m g q i k)

theorem iconv_exact (ht : Topo m g) (hq : Quantized B m g q) (hn : n < B)
    (hc : StoredOrders B m n g q C) (hi : i < m) (ha : a < m) (hl : l < n) :
    iconv C a i n l = encode ((n+1)*B*m) (convTerms (parallel n m g q) a i n l) := by
  have h := (lower_grid ht hq ha (Nat.le_of_lt hn) hl).encode_mul
    (lower_grid ht hq hi (Nat.le_of_lt hn) (Nat.sub_le n l))
  rw [← Nat.add_mul, ← Nat.add_mul, show l+1+(n-l) = n+1 by omega] at h
  rw [iconv, hc a ha (l+1) hl, hc i hi (n-l) (Nat.sub_le n l)]
  exact h.symm

theorem iconv_prefix_exact (ht : Topo m g) (hq : Quantized B m g q) (hn : n < B)
    (hc : StoredOrders B m n g q C) (hi : i < m) (ha : a < m) (hl : l ≤ n) :
    isum l (iconv C a i n) =
      encode ((n+1)*B*m) (rs l (convTerms (parallel n m g q) a i n)) :=
  encode_rs (fun _ hj => conv_term_grid ht hq hi ha hn (Nat.lt_of_lt_of_le hj hl))
    (fun _ hj => iconv_exact ht hq hn hc hi ha (Nat.lt_of_lt_of_le hj hl))

private theorem neg_cast (k : Nat) : (((-1:Int)^k : Int) : Rat) = neg k := by
  unfold neg
  induction k with
  | zero => rw [Int.pow_zero, Rat.intCast_one, Rat.pow_zero]
  | succ k ih => rw [Int.pow_succ, Rat.intCast_mul, Rat.intCast_neg, Rat.intCast_one,
      ih, Rat.pow_succ]

theorem irhs_exact (ht : Topo m g) (hq : Quantized B m g q) (hn : n < B)
    (hc : StoredOrders B m n g q C) (hi : i < m) :
    irhs B m g C n i = encode ((n+1)*B*m) (rhs g (parallel n m g q) n i) := by
  have h := ht i hi
  unfold irhs rhs
  cases e : g i with
  | plus =>
    cases n <;> simp [pos, encode_zero, encode_one]
  | minus =>
    symm
    apply encode_of_cast
    rw [Rat.intCast_mul, radix_cast, neg_cast]
  | inv a =>
    rw [e, Row.earlier] at h
    have ha := Nat.lt_trans h hi
    have hs := conv_prefix_grid ht hq hi ha hn (Nat.le_refl _)
    exact (congrArg (fun z : Int => -z) (iconv_prefix_exact ht hq hn hc hi ha (Nat.le_refl _))).trans
      hs.encode_neg.symm
  | avg _ _ => exact (encode_zero _).symm

theorem idot_exact (ht : Topo m g) (hq : Quantized B m g q) (hn : n < B)
    (hc : StoredOrders B m n g q C) (hi : i < m) (hl : l < m) :
    idot B m g (igeom B m g (weightCodes B q)) C n i l =
      encode (temp B m (n+1)) (dot m g q n i l) := by
  rw [idot, igeom_exact hq i hi l hl, irhs_exact ht hq hn hc hl]
  exact ((geom_grid hq i hi l hl).encode_mul (rhs_grid ht hq hn hl)).symm

theorem idot_prefix_exact (ht : Topo m g) (hq : Quantized B m g q) (hn : n < B)
    (hc : StoredOrders B m n g q C) (hi : i < m) (hl : l ≤ m) :
    isum l (idot B m g (igeom B m g (weightCodes B q)) C n i) =
      encode (temp B m (n+1)) (rs l (dot m g q n i)) :=
  encode_rs (fun _ hj => dot_term_grid ht hq hn hi (Nat.lt_of_lt_of_le hj hl))
    (fun _ hj => idot_exact ht hq hn hc hi (Nat.lt_of_lt_of_le hj hl))

theorem update_exact (ht : Topo m g) (hq : Quantized B m g q) (hn : n < B)
    (hc : StoredOrders B m n g q C) (hi : i < m) :
    let z := isum m (idot B m g (igeom B m g (weightCodes B q)) C n i)
    z % radix (2^rounds m*B) = 0 ∧
      z / radix (2^rounds m*B) = encode ((n+1)*B*m) (parallel (n+1) m g q i (n+1)) := by
  have e : parallel (n+1) m g q i (n+1) = rs m (dot m g q n i) := by
    simp only [parallel, fill, ite_true]
    rfl
  dsimp only
  rw [idot_prefix_exact ht hq hn hc hi (Nat.le_refl _), e]
  exact (product_grid ht hq hn hi).shrink _

theorem itable_exact (ht : Topo m g) (hq : Quantized B m g q) (hn : n ≤ B) :
    StoredOrders B m n g q (itable B m g (weightCodes B q) n) := by
  induction n with
  | zero =>
    intro i _ k hk
    have : k = 0 := by omega
    subst k
    simp only [itable, ifill, parallel, fill, ite_true, encode_one, Nat.zero_mul]
    rfl
  | succ n ih =>
    have hc := ih (Nat.le_of_lt hn)
    intro i hi k hk
    by_cases h : k = n+1
    · subst k
      simp only [itable, ifill, ite_true]
      exact (update_exact ht hq hn hc hi).2
    · have hk' : k ≤ n := by omega
      rw [parallel_prefix (m := m) g q (Nat.le_succ n) i k hk']
      simp only [itable, ifill, ite_eq_right h]
      exact hc i hi k hk'

/-- Every actual division in the integer recurrence has zero remainder, also for negative z. -/
theorem no_truncation (ht : Topo m g) (hq : Quantized B m g q) (hn : n < B) (hi : i < m) :
    let w := weightCodes B q
    let z := isum m (idot B m g (igeom B m g w) (itable B m g w n) n i)
    z % radix (2^rounds m*B) = 0 ∧
      z / radix (2^rounds m*B) = encode ((n+1)*B*m) (parallel B m g q i (n+1)) := by
  rw [parallel_prefix (m := m) g q hn i (n+1) (Nat.le_refl _)]
  exact update_exact ht hq hn (itable_exact ht hq (Nat.le_of_lt hn)) hi

theorem integer_coeff (ht : Topo m g) (hq : Quantized B m g q) (hi : i < m) (hk : k ≤ B) :
    decode (k*B*m) (itable B m g (weightCodes B q) B i k) = parallel B m g q i k := by
  rw [itable_exact ht hq (Nat.le_refl B) i hi k hk]
  exact (column_grid ht hq hi hk).decode_encode

#print axioms iconv_prefix_exact
#print axioms irhs_exact
#print axioms idot_prefix_exact
#print axioms itable_exact
#print axioms no_truncation
#print axioms integer_coeff

end CCV.Series
