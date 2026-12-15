import CCV.MixedCoefficients.System
import CCV.Series.Budget

namespace CCV.MixedCoefficients
open CCV.MixedSeries CCV.MixedBridge CCV.Sharing

variable {n k k' p p' b b' h h' : Nat}

theorem widen {R : System Fraction} (hs : SmallInput n b R) (hb : b ≤ b') :
    SmallInput n b' R := by
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have up {q : Fraction} (h : ShortEntry b q) : ShortEntry b' q :=
    ⟨Nat.le_trans h.1 he, Nat.le_trans h.2 he⟩
  exact ⟨fun i hi => up (hs.source i hi), fun i hi j hj => up (hs.linear i hi j hj),
    fun i hi j hj s hs' => up (hs.quad i hi j hj s hs')⟩

theorem entryBits_mono (hk : k ≤ k') (hp : p ≤ p') (hb : b ≤ b') (hh : h ≤ h') :
    entryBits k p b h ≤ entryBits k' p' b' h' := by
  dsimp only [entryBits, rowBits, loadBits, basisBits, labelBits, lcBits, rawBits,
    kernelBits, linvBits, jordanBits, invBits, detBits, dotBits]
  repeat' first | assumption | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

/-- The signed grid has `p + (h+4) + 2` bits. The negative endpoint is allowed. -/
def stageBits (k p h : Nat) := entryBits k p (p+(h+4)+1) h

theorem stageBits_poly {k p h : Nat → Nat} (hk : Poly k) (hp : Poly p) (hh : Poly h) :
    Poly (fun i => stageBits (k i) (p i) (h i)) :=
  entryBits_poly hk hp ((hp.add (hh.add (Poly.const 4))).add (Poly.const 1)) hh

theorem stageBits_mono (hk : k ≤ k') (hp : p ≤ p') (hh : h ≤ h') :
    stageBits k p h ≤ stageBits k' p' h' := entryBits_mono hk hp (by omega) hh

/-- A second, shape-only bound works with either the paid count or the full
    record count. Here `n` bounds both the number of gates and `k`. -/
def capStages (n : Nat) := 4096*(n+1)
def capGridBits (n : Nat) :=
  8 * (capStages n + ((17*n+1)*(n+1) + (n+1) + capStages n + 8) + 4)
def uniformBits (n : Nat) := stageBits n (capGridBits n) (capStages n)

theorem uniformBits_poly : Poly uniformBits := by
  have hn := Poly.param.add (Poly.const 1)
  have hs : Poly capStages := (Poly.const 4096).mul hn
  have hc := (((Poly.const 17).mul Poly.param).add (Poly.const 1)).mul hn
  have he := ((hc.add hn).add hs).add (Poly.const 8)
  have hp : Poly capGridBits := (Poly.const 8).mul ((hs.add he).add (Poly.const 4))
  exact stageBits_poly Poly.param hp hs

theorem stages_le_cap {s : Nat} (hs : s ≤ n) : 4096 * Capacity.blocks s ≤ capStages n := by
  apply Nat.mul_le_mul_left
  apply Capacity.blocks_le.mpr
  have ht := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 1 ≤ 3)
  rw [Nat.pow_one] at ht
  exact Nat.lt_of_le_of_lt hs ht

theorem uniform_bound {r : Nat} (hk : k ≤ n) (hr : r ≤ 17*n+1) (hh : h ≤ capStages n) :
    stageBits k (8*(h + Series.rounds (r*(k+1) + (k+1) + h + 8) + 4)) h ≤ uniformBits n := by
  apply stageBits_mono hk _ hh
  apply Nat.mul_le_mul_left
  have hl := Series.rounds_le (r*(k+1) + (k+1) + h + 8)
  have hw : r*(k+1) ≤ (17*n+1)*(n+1) := Nat.mul_le_mul hr (Nat.succ_le_succ hk)
  omega

#print axioms entryBits_mono
#print axioms stageBits_poly
#print axioms uniformBits_poly
#print axioms uniform_bound

end CCV.MixedCoefficients
