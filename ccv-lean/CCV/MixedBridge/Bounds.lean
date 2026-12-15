import CCV.MixedSeries.Direct
import CCV.MixedDag.Width
import CCV.MixedDag.Ports

namespace CCV.MixedBridge
open Series MixedSeries MixedDag

variable {m n b i : Nat} {F : System Int}

def slope (n b : Nat) := b + n + n + 2
def budget (n b : Nat) := (2*n+1) * slope n b

/-- A direct expansion pays b bits for a coefficient, n per summation,
    and two additions. The weight decreases across every product. -/
theorem direct_bound (h : Ordered m n F) (hb : SmallSystem n b F) (hi : i < n) :
    (direct n F i).natAbs ≤ 2^(weight m i * slope n b) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    let s := slope n b
    let e := (weight m i - 1)*s + b
    have lin (j : Nat) (hj : j < n) : (F.A i j * direct n F j).natAbs ≤ 2^e := by
      by_cases z : F.A i j = 0
      · rw [z, Int.zero_mul]; exact Nat.zero_le _
      have lt := h.linear i hi j hj z
      have he := Nat.mul_le_mul_right s (show weight m j ≤ weight m i - 1 by
        have := weight_mono m lt; omega)
      rw [Int.natAbs_mul]
      refine Nat.le_trans (Nat.mul_le_mul (hb.A i hi j hj) (ih j lt hj)) ?_
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold e; unfold s at *; omega)
    have quad (j : Nat) (hj : j < n) (k : Nat) (hk : k < n) :
        (F.Q i j k * (direct n F j * direct n F k)).natAbs ≤ 2^e := by
      by_cases z : F.Q i j k = 0
      · rw [z, Int.zero_mul]; exact Nat.zero_le _
      obtain ⟨lj,lk⟩ := h.parents hi hj hk z
      have l := weight_quad h.pos (h.quad i hi j hj k hk z)
      have he := Nat.mul_le_mul_right s (show weight m j + weight m k ≤ weight m i - 1 by omega)
      rw [Nat.add_mul] at he
      rw [Int.natAbs_mul, Int.natAbs_mul]
      refine Nat.le_trans (Nat.mul_le_mul (hb.Q i hi j hj k hk) (Nat.mul_le_mul
        (ih j lj hj) (ih k lk hk))) ?_
      rw [← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold e; unfold s at *; omega)
    have hl : (isum n (fun j => F.A i j * direct n F j)).natAbs ≤ 2^(n+e) :=
      SmallVec.isum_bound lin
    have hq : (isum n (fun j => isum n (fun k => F.Q i j k *
        (direct n F j * direct n F k)))).natAbs ≤ 2^(n+(n+e)) :=
      SmallVec.isum_bound (fun j hj => SmallVec.isum_bound (quad j hj))
    have hl' := Nat.le_trans hl (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left (n+e) n))
    have hu := Nat.le_trans (hb.u i hi) (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show b ≤ n+(n+e) by unfold e; omega))
    have eq : weight m i * slope n b = n+(n+e)+2 := by
      have hp := weight_pos m i
      have ha := Nat.succ_mul (weight m i-1) s
      rw [show (weight m i-1).succ = weight m i by omega] at ha
      unfold e s slope at *
      omega
    rw [direct_eq h hi, evalRow, eq, Nat.pow_add]
    omega

theorem bounds (h : Ordered m n F) (hb : SmallSystem n b F) : Bounds m n (budget n b) F := by
  have he : b ≤ budget n b := Nat.le_trans (show b ≤ slope n b by unfold slope; omega)
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have up {z : Int} (hz : z.natAbs ≤ 2^b) : z.natAbs ≤ 2^budget n b :=
    Nat.le_trans hz (Nat.pow_le_pow_right (by decide) he)
  refine ⟨⟨fun i hi => up (hb.u i hi),fun i hi j hj => up (hb.A i hi j hj),
    fun i hi j hj k hk => up (hb.Q i hi j hj k hk)⟩,?_⟩
  intro r _ i hi
  rw [iterate_direct h _ hi]
  split
  · exact Nat.le_trans (direct_bound h hb hi) (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.le_trans (weight_bound m i) (by omega))))
  · exact Nat.zero_le _

#print axioms direct_bound
#print axioms bounds

end CCV.MixedBridge
