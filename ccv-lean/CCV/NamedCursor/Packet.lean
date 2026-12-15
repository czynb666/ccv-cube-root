import CCV.NamedCursor.Layout
import CCV.TreeCursor.TwigBit

namespace CCV.NamedCursor.Packet
open IndexExpr Replay NamedGraph
open CCV.IndexExpr.Shape (dim)

/-- Four fixed-size fields and a leading one. No requested bit, gate ID,
    assignment, time, or wire is included in the size parameter. -/
def pack (m w n s : Nat) :=
  let b := 2 ^ sizeBits (tape m w n)
  (((1*b+m)*b+w)*b+n)*b+min (rows w n) s

def radix : Expr 0 := TreeCursor.Twig.place .param (Expr.param.log / 4)

def plan : Plan :=
  let q := Expr.param / radix
  ⟨q/radix/radix%radix, q/radix%radix, q%radix, Expr.param%radix⟩

private theorem digits (m w n s : Nat) :
    let b := 2 ^ sizeBits (tape m w n)
    m < b ∧ w < b ∧ n < b ∧ min (rows w n) s < b := by
  have h : tape m w n + 2 < 2 ^ sizeBits (tape m w n) := Nat.lt_log2_self
  have hw := Nat.le_mul_of_pos_left (2+w+n+n)
    (show 0 < Encoding.Extra.Named.size m w n from Nat.succ_pos _)
  unfold tape rows at *
  omega

private theorem field {x b y v : Nat} (h : v ≤ x ∧ x < 2*v) (hy : y < b) :
    v*b ≤ x*b+y ∧ x*b+y < 2*(v*b) := by
  have ha := Nat.mul_le_mul_right b h.1
  have hh := Nat.mul_le_mul_right b h.2
  rw [Nat.succ_mul, Nat.mul_assoc 2] at hh
  omega

theorem bounds (m w n s : Nat) :
    let k := sizeBits (tape m w n)
    2^(k*4) ≤ pack m w n s ∧ pack m w n s < 2*2^(k*4) := by
  intro k
  obtain ⟨hm,hw,hn,hs⟩ := digits m w n s
  rw [Nat.pow_mul, show (2^k)^4 = (((1*2^k)*2^k)*2^k)*2^k by simp only [Nat.pow_succ, Nat.pow_zero]]
  exact field (field (field (field (by decide : 1 ≤ 1 ∧ 1 < 2*1) hm) hw) hn) hs

theorem length_le (m w n s : Nat) : tape m w n ≤ pack m w n s := by
  have h : tape m w n+2 < 2^sizeBits (tape m w n) := Nat.lt_log2_self
  exact Nat.le_trans (by omega : tape m w n ≤ 2^sizeBits (tape m w n))
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (bounds m w n s).1)

theorem short (m w n s : Nat) : sizeBits (pack m w n s) ≤ 6 * sizeBits (tape m w n) := by
  let k := sizeBits (tape m w n)
  have hk : 0 < k := Nat.succ_pos _
  have hb : pack m w n s < 2*2^(k*4) := (bounds m w n s).2
  have := Nat.two_pow_pos (k*4)
  apply (Nat.log2_lt (show pack m w n s + 2 ≠ 0 by omega)).mpr
  refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) (show k*4+2 ≤ 6*k by omega))
  rw [Nat.pow_add]; omega

theorem radix_eq (m w n s : Nat) : dim radix (pack m w n s) = 2 ^ sizeBits (tape m w n) := by
  let z := pack m w n s
  let k := sizeBits (tape m w n)
  obtain ⟨hl,hh⟩ : 2^(k*4) ≤ z ∧ z < 2*2^(k*4) := bounds m w n s
  have hz : z ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hl)
  have low := (Nat.le_log2 hz).mpr hl
  have high : z.log2 < k*4 + 1 := (Nat.log2_lt hz).mpr (by rw [Nat.pow_succ]; omega)
  have hb : 2^k ≤ z := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hl
  rw [dim, radix, TreeCursor.Twig.eval_place]
  change min (z+1) (2^(z.log2/4)) = 2^k
  rw [show z.log2/4 = k by omega, Nat.min_eq_right (by omega)]

theorem decode (m w n s : Nat) :
    let z := pack m w n s
    plan.M z = m ∧ plan.W z = w ∧ plan.N z = n ∧ plan.S z = min (rows w n) s := by
  let z := pack m w n s
  let b := 2 ^ sizeBits (tape m w n)
  obtain ⟨hm,hw,hn,hs⟩ := digits m w n s
  obtain ⟨h1,t1⟩ := Sharing.lane_unpack (((1*b+m)*b+w)*b+n) hs
  obtain ⟨h2,t2⟩ := Sharing.lane_unpack ((1*b+m)*b+w) hn
  obtain ⟨h3,t3⟩ := Sharing.lane_unpack (1*b+m) hw
  have t4 := (Sharing.lane_unpack 1 hm).2
  let r := dim radix z
  change z/r/r/r%r = m ∧ z/r/r%r = w ∧ z/r%r = n ∧ z%r = _
  rw [show r = b from radix_eq m w n s]
  change z/b = _ at h1
  rw [h1, h2, h3]
  exact ⟨t4,t3,t2,t1⟩

#print axioms bounds
#print axioms short
#print axioms decode

end CCV.NamedCursor.Packet
