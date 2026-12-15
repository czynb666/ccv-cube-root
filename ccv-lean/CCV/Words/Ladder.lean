import CCV.Words.Gates
import CCV.Words.Division

namespace CCV.Words.Bits

open Wire
variable {H t d W s k b : Nat} {x y z : Word}

/-- Double the number of terms. `u^(2^k)` is a one-hot wire since `u = 2^s`. -/
def ladder (H t s : Nat) (z : Word) : Nat → Word × Word
  | 0 => (z, unitAt 0)
  | k+1 =>
    let p := ladder H t s z k
    (times H t p.1 p.1, times H t (add H (unitAt (s * 2^k)) p.1) p.2)

theorem ladder_val (ρ : Nat → Bool) (ht : 2*divBits W ≤ 2^H)
    (hz : val ρ (divBits W) z = 2^s - b) (hb : 0 < b) (hbu : b ≤ 2^s)
    (hs : s ≤ W) (hk : 2^k ≤ 2*W) :
    val ρ (divBits W) (ladder H (divBits W) s z k).1 = (2^s-b)^(2^k) ∧
    val ρ (divBits W) (ladder H (divBits W) s z k).2 = geom (2^s) (2^s-b) (2^k) := by
  have hw := divBits_gt W
  induction k with
  | zero =>
    simp [ladder, hz, unit_val, show 0 < divBits W by omega, geom]
  | succ k ih =>
    have he : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [he] at hk ⊢
    have hk' : 2^k ≤ 2*W := by omega
    obtain ⟨hp, hg⟩ := ih hk'
    obtain ⟨hadd, _, hsq, hprod⟩ := geom_double_width hb hbu hs hk
    let p := ladder H (divBits W) s z k
    have hu : val ρ (divBits W) (unitAt (s * 2^k)) = (2^s)^(2^k) := by
      have := divBits_exp hs hk'
      rw [unit_val, ite_eq_left (by omega), Nat.pow_mul]
    have hsum : val ρ (divBits W) (add H (unitAt (s * 2^k)) p.1) =
        (2^s)^(2^k) + (2^s-b)^(2^k) := by
      rw [val_add ρ (show divBits W ≤ 2^H by omega), hu, hp, Nat.mod_eq_of_lt hadd]
    constructor
    · change val ρ (divBits W) (times H (divBits W) p.1 p.1) = _
      rw [times_val ρ ht, hp, Nat.mod_eq_of_lt hsq, Nat.two_mul, Nat.pow_add]
    · change val ρ (divBits W) (times H (divBits W) (add H (unitAt (s * 2^k)) p.1) p.2) = _
      rw [times_val ρ ht, hsum, hg, Nat.mod_eq_of_lt hprod, geom_double]

theorem ladder_depth (ht : 2*t ≤ 2^H) (hz : Shallow t z d) (s k : Nat) :
    Shallow t (ladder H t s z k).1 (d + k*(2*layer H)) ∧
    Shallow t (ladder H t s z k).2 (d + k*(2*layer H)) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero]
    exact ⟨hz, unit_depth _⟩
  | succ k ih =>
    have hp := times_depth ht ih.1 ih.1
    have ha := plus_depth (show t ≤ 2^H by omega) (unit_depth (s * 2^k)) ih.1
    have hg := times_depth ht ha (ih.2.mono (Nat.le_add_right _ _))
    rw [Nat.succ_mul]
    exact ⟨hp.mono (by omega), hg.mono (by omega)⟩

def approx (H t s k : Nat) (x y : Word) : Word :=
  let z := sub H (unitAt s) y
  drop t (s * 2^k) (times H t x (ladder H t s z k).2)

theorem approx_val (ρ : Nat → Bool) (ht : 2*divBits W ≤ 2^H)
    (ha : val ρ (divBits W) x < 2^W) (hb : 0 < val ρ (divBits W) y)
    (hbu : val ρ (divBits W) y ≤ 2^s) (hs : s ≤ W) (hk : 2^k ≤ 2*W) :
    val ρ (divBits W) (approx H (divBits W) s k x y) =
      geomApprox (val ρ (divBits W) x) (val ρ (divBits W) y) s (2^k) := by
  have hw := divBits_gt W
  have hu : val ρ (divBits W) (unitAt s) = 2^s := by rw [unit_val, ite_eq_left (by omega)]
  have hz : val ρ (divBits W) (sub H (unitAt s) y) = 2^s - val ρ (divBits W) y := by
    rw [val_sub_of_le ρ (show divBits W ≤ 2^H by omega) (by rwa [hu]), hu]
  have hg := (ladder_val ρ ht hz hb hbu hs hk).2
  have hm := (geom_width ha hb hbu hs hk).2.2.2
  rw [approx, drop_val, times_val ρ ht, hg, Nat.mod_eq_of_lt hm, geomApprox]

theorem approx_depth (ht : 2*t ≤ 2^H) (hx : Shallow t x d) (hy : Shallow t y d) (s k : Nat) :
    Shallow t (approx H t s k x y) (d + k*(2*layer H) + 2*layer H) := by
  have hz := minus_depth H (unit_depth s) hy
  have hg := (ladder_depth ht hz s k).2
  have hm := times_depth ht (hx.mono (by omega)) hg
  exact (drop_depth _ hm).mono (by omega)

#print axioms ladder_val
#print axioms ladder_depth
#print axioms approx_val
#print axioms approx_depth

end CCV.Words.Bits
