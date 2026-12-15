import CCV.LayerCursor.Normalize

namespace CCV.LayerCursor.Packed
open IndexExpr Replay RowLayout Sharing
open IndexExpr.Shape (dim)

/-- Four low digits following a sentinel. For `b = L+2`, the resulting
    number is between `b^5` and `(b+1)^5`, so no delimiter tape is needed. -/
def pack (b a n m c : Nat) := (((b*b+a)*b+n)*b+m)*b+c

def encode (w n m cap : Nat) := pack (inputs w n m + 2) (field w n) n m (min n cap)

def radix : Expr 0 := .sum .param (.iteLt .param ((Expr.var 0 + 1).powC 5) 0 1)

def shape : Shape :=
  let x : Expr 0 := .param
  let y := x / radix
  let u := y / radix
  ⟨(u / radix) % radix, u % radix, y % radix, x % radix⟩

private theorem range {b a n m c : Nat} (ha : a < b) (hn : n < b) (hm : m < b) (hc : c < b) :
    b^5 ≤ pack b a n m c ∧ pack b a n m c < b^5 + b^4 := by
  have bound := lane_bound (lane_bound (lane_bound
    (show b*b+a < (b+1)*b by rw [Nat.succ_mul]; omega) hn) hm) hc
  have low : b*b*b*b*b ≤ pack b a n m c := by
    have step {x y : Nat} (h : x ≤ y) (i : Nat) : x*b ≤ y*b+i :=
      Nat.le_trans (Nat.mul_le_mul_right b h) (Nat.le_add_right _ _)
    exact step (step (step (Nat.le_add_right (b*b) a) n) m) c
  have hi : (b+1)*b*b*b*b = b*b*b*b*b + b*b*b*b := by
    rw [Nat.succ_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  rw [hi] at bound
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  exact ⟨low, bound⟩

private theorem count {z b : Nat} (lo : b^5 ≤ z) (hi : z < (b+1)^5) (k : Nat) :
    total (fun j => if z < (j+1)^5 then 0 else 1) k = min k b := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total, ih]
    by_cases h : k < b
    · have hle := Nat.le_trans (Nat.pow_le_pow_left (show k+1 ≤ b from h) 5) lo
      rw [ite_eq_right (Nat.not_lt_of_ge hle)]
      omega
    · have hlt := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_left (show b+1 ≤ k+1 by omega) 5)
      rw [ite_eq_left hlt]
      omega

private theorem radix_eq {b a n m c : Nat} (ha : a < b) (hn : n < b) (hm : m < b) (hc : c < b) :
    dim radix (pack b a n m c) = b := by
  let z := pack b a n m c
  obtain ⟨lo, ub⟩ := range ha hn hm hc
  have hi : z < (b+1)^5 := by
    have h : b^5+b^4 = b^4*(b+1) := by rw [Nat.pow_succ b 4, Nat.mul_succ]
    rw [h] at ub
    rw [Nat.pow_succ (b+1) 4]
    exact Nat.lt_of_lt_of_le ub (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ b) 4))
  have h1 : b ≤ z := by
    have h := Nat.pow_le_pow_right (Nat.zero_lt_of_lt ha) (by decide : 1 ≤ 5)
    rw [Nat.pow_one] at h
    exact Nat.le_trans h lo
  unfold dim radix
  rw [Expr.eval]
  simp only [Expr.eval, Expr.eval_powC]
  exact (count lo hi z).trans (Nat.min_eq_right h1)

theorem unpack {b a n m c : Nat} (ha : a < b) (hn : n < b) (hm : m < b) (hc : c < b) :
    let z := pack b a n m c
    dim shape.w z = a ∧ dim shape.n z = n ∧ dim shape.m z = m ∧ dim shape.cap z = c := by
  intro z
  let B := dim radix z
  change z/B/B/B%B = a ∧ z/B/B%B = n ∧ z/B%B = m ∧ z%B = c
  obtain ⟨e₁, t₁⟩ := lane_unpack (((b*b+a)*b+n)*b+m) hc
  obtain ⟨e₂, t₂⟩ := lane_unpack ((b*b+a)*b+n) hm
  obtain ⟨e₃, t₃⟩ := lane_unpack (b*b+a) hn
  rw [show B = b from radix_eq ha hn hm hc]
  unfold z pack
  rw [e₁, t₁, e₂, t₂, e₃, t₃, (lane_unpack b ha).2]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem represents (w n m cap : Nat) : Represents shape (encode w n m cap) w n m cap := by
  obtain ⟨hw, hn, hm, hc, _⟩ := Port.digits (n := n) (cap := cap) (q := .flag) w m trivial
  obtain ⟨ew, en, em, ec⟩ := unpack hw hn hm hc
  unfold encode
  refine ⟨en, ?_, ?_, ?_⟩
  · rw [Shape.family, ew, en, em, ec, Normalize.graph]
  · rw [ew, en, em, ec, Normalize.depth]
  · intro q
    rw [ew, en, em, ec, Normalize.address]

private theorem sixth {b x : Nat} (hb : 2 ≤ b) (hx : x < b^5+b^4) : x+2 ≤ b^6 := by
  have h4 : 2 ≤ b^4 := Nat.le_trans (by decide : 2 ≤ 2^4) (Nat.pow_le_pow_left hb 4)
  have h5 : b^4*2 ≤ b^5 := by rw [Nat.pow_succ b 4]; exact Nat.mul_le_mul_left _ hb
  have h6 : b^5*2 ≤ b^6 := by rw [Nat.pow_succ b 5]; exact Nat.mul_le_mul_left _ hb
  omega

theorem polynomial (w n m cap : Nat) : encode w n m cap + 2 ≤ (inputs w n m + 2)^6 := by
  obtain ⟨hw, hn, hm, hc, _⟩ := Port.digits (n := n) (cap := cap) (q := .flag) w m trivial
  exact sixth (by omega) (range hw hn hm hc).2

theorem bits (w n m cap : Nat) : sizeBits (encode w n m cap) ≤ 6 * sizeBits (inputs w n m) := by
  change (encode w n m cap + 2).log2 < _
  apply (Nat.log2_lt (by omega)).mpr
  rw [Nat.mul_comm, Nat.pow_mul]
  exact Nat.lt_of_le_of_lt (polynomial w n m cap)
    (Nat.pow_lt_pow_left (show inputs w n m + 2 < 2^sizeBits (inputs w n m) from Nat.lt_log2_self)
      (by decide))

#print axioms unpack
#print axioms represents
#print axioms bits

end CCV.LayerCursor.Packed
