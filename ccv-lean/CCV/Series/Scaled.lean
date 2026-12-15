import CCV.Series.Precision

namespace CCV.Series

abbrev IVec := Nat → Int
abbrev IMat := Nat → IVec

def isum : Nat → IVec → Int
  | 0, _ => 0
  | n+1, f => isum n f + f n

def radix (p : Nat) : Int := ((2^p : Nat) : Int)
def encode (p : Nat) (x : Rat) : Int := (x * (2:Rat)^p).floor
def decode (p : Nat) (z : Int) : Rat := (z:Rat) / (2:Rat)^p

variable {p r e n : Nat} {x y : Rat} {z : Int}

theorem two_add (p r : Nat) : (2:Rat)^(p+r) = 2^p * 2^r := by
  simpa only [Rat.natCast_pow, Rat.natCast_ofNat, Rat.natCast_mul] using
    congrArg (fun t : Nat => (t : Rat)) (Nat.pow_add 2 p r)

theorem two_mono {p r : Nat} (h : p ≤ r) : (2:Rat)^p ≤ 2^r := by
  simpa only [Rat.natCast_pow, Rat.natCast_ofNat] using
    Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) h)

theorem radix_cast (p : Nat) : (radix p : Rat) = (2:Rat)^p := by
  rw [radix, Rat.intCast_natCast, Rat.natCast_pow, Rat.natCast_ofNat]

theorem radix_ne (p : Nat) : radix p ≠ 0 := by
  have := Nat.two_pow_pos p
  unfold radix
  omega

theorem encode_of_cast (h : (z:Rat) = x * (2:Rat)^p) : encode p x = z := by
  rw [encode, ← h]
  exact Int.le_antisymm (Rat.intCast_le_intCast.mp (Rat.floor_le _))
    (Rat.le_floor_iff.mpr Rat.le_refl)

theorem Grid.cast_encode (h : Grid p x) : (encode p x : Rat) = x * (2:Rat)^p := by
  obtain ⟨v, hv⟩ := grid_iff.mp h
  have he : (v:Rat) = x * (2:Rat)^p := by
    rw [hv, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide)))]
  rw [encode_of_cast he, he]

theorem Grid.decode_encode (h : Grid p x) : decode p (encode p x) = x := by
  rw [decode, h.cast_encode, Rat.div_def, Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.pow_pos (by decide))), Rat.mul_one]

theorem encode_zero (p : Nat) : encode p 0 = 0 := by
  apply encode_of_cast
  rw [Rat.intCast_zero, Rat.zero_mul]

theorem encode_one (p : Nat) : encode p 1 = radix p := by
  apply encode_of_cast
  rw [radix_cast, Rat.one_mul]

theorem Grid.encode_add (h : Grid p x) (k : Grid p y) :
    encode p (x+y) = encode p x + encode p y := by
  apply encode_of_cast
  rw [Rat.intCast_add, h.cast_encode, k.cast_encode, Rat.add_mul]

theorem Grid.encode_neg (h : Grid p x) : encode p (-x) = -encode p x := by
  apply encode_of_cast
  rw [Rat.intCast_neg, h.cast_encode]
  grind

theorem Grid.encode_sub (h : Grid p x) (k : Grid p y) :
    encode p (x-y) = encode p x - encode p y := by
  rw [show x-y = x + -y by grind, h.encode_add k.neg, k.encode_neg, Int.sub_eq_add_neg]

theorem Grid.encode_mul (h : Grid p x) (k : Grid r y) :
    encode (p+r) (x*y) = encode p x * encode r y := by
  apply encode_of_cast
  rw [Rat.intCast_mul, h.cast_encode, k.cast_encode, two_add]
  grind

theorem Grid.align (h : Grid p x) (r : Nat) :
    encode (r+p) x = encode p x * radix r := by
  apply encode_of_cast
  rw [Rat.intCast_mul, h.cast_encode, radix_cast, Nat.add_comm r p, two_add, Rat.mul_assoc]

theorem Grid.align_to (h : Grid p x) (hr : p ≤ r) :
    encode r x = encode p x * radix (r-p) := by
  simpa only [Nat.sub_add_cancel hr] using h.align (r-p)

theorem Grid.shrink (h : Grid p x) (r : Nat) :
    encode (r+p) x % radix r = 0 ∧ encode (r+p) x / radix r = encode p x := by
  rw [h.align]
  exact ⟨Int.emod_eq_zero_of_dvd ⟨encode p x, Int.mul_comm _ _⟩,
    Int.mul_ediv_cancel _ (radix_ne _)⟩

theorem encode_rs {f : Seq} {z : IVec} (hf : ∀ j, j < n → Grid p (f j))
    (hz : ∀ j, j < n → z j = encode p (f j)) : isum n z = encode p (rs n f) := by
  induction n with
  | zero => exact (encode_zero _).symm
  | succ n ih =>
    have h := fun j hj => hf j (Nat.lt_succ_of_lt hj)
    rw [isum, rs_succ, (grid_rs h).encode_add (hf n (Nat.lt_succ_self n)),
      ih h (fun j hj => hz j (Nat.lt_succ_of_lt hj)), hz n (Nat.lt_succ_self n)]

/-- The scaled signed numerator fits into p+e+2 two's complement bits. -/
def Fits (p e : Nat) (x : Rat) : Prop :=
  decode p (encode p x) = x ∧ -radix (p+e+1) ≤ encode p x ∧ encode p x < radix (p+e+1)

theorem Grid.fits (h : Grid p x) (hb : -((2:Rat)^e) ≤ x ∧ x ≤ 2^e) : Fits p e x := by
  have hp : 0 ≤ (2:Rat)^p := Rat.pow_nonneg (by decide)
  have hi : encode p x ≤ radix (p+e) := by
    rw [← Rat.intCast_le_intCast, h.cast_encode, radix_cast, Nat.add_comm p e, two_add]
    exact Rat.mul_le_mul_of_nonneg_right hb.2 hp
  have lo : -radix (p+e) ≤ encode p x := by
    rw [← Rat.intCast_le_intCast, Rat.intCast_neg, h.cast_encode, radix_cast,
      Nat.add_comm p e, two_add]
    have t := Rat.mul_le_mul_of_nonneg_right hb.1 hp
    grind
  have lt : radix (p+e) < radix (p+e+1) :=
    Int.ofNat_lt.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  exact ⟨h.decode_encode, by omega, by omega⟩

#print axioms Grid.decode_encode
#print axioms Grid.shrink
#print axioms Grid.fits
#print axioms encode_rs

end CCV.Series
