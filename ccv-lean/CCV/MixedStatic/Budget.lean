import CCV.MixedStatic.Port
import CCV.MixedStatic.Table
import CCV.MixedProbe.Budget
import CCV.MixedBridge.Budget
import CCV.MixedSchedule.Bounds

namespace CCV.MixedStatic
open Sharing MixedSchedule
open MixedInput (inputs)
open MixedBridge (precision)
open Replay (sizeBits)

def entryN (m P k : Nat) := pairBitsN (precision P k) (MixedProbe.cost m P (k+1))

/-- With no records the atom dimension need not be paid for by the tape. -/
def staticN (m P k : Nat) :=
  if P = 0 then 2 else tableN (variables P (k+1)) (entryN m P k)

def staticD (m P k : Nat) := if P = 0 then 0 else MixedProbe.delay m P (k+1)

def totalN (m P k : Nat) := MixedInput.cost m P (k+1) + staticN m P k
def totalD (m P k : Nat) := MixedInput.latency m P (k+1) + staticD m P k

private theorem pair_mono {B B' N N' : Nat} (hb : B ≤ B') (hn : N ≤ N') :
    pairBitsN B N ≤ pairBitsN B' N' := by
  have h := Nat.mul_le_mul (Nat.add_le_add_right hb 2) hn
  exact Nat.add_le_add h h

private theorem table_mono {n n' N N' : Nat} (hn : n ≤ n') (ha : N ≤ N') :
    tableN n N ≤ tableN n' N' :=
  Nat.add_le_add_left (Nat.mul_le_mul hn (Nat.mul_le_mul (Nat.succ_le_succ hn) ha)) 2

private def power (a l : Nat) := (l+2)^a
private theorem poly_power (a : Nat) : Poly (power a) := ⟨a, fun _ => Nat.le_refl _⟩

/-- The width is the one used by the integer step, not an extra input parameter. -/
theorem precision_bound : ∃ c, ∀ m P k, 0 < P →
    precision P k ≤ (inputs m P (k+1) + 2)^c := by
  obtain ⟨c,hc⟩ := MixedBridge.shape_bound
  refine ⟨c, ?_⟩
  intro m P k hp
  have h := (Bounds.nonempty m (k+1) hp).1
  exact Nat.le_trans (show precision P k ≤ MixedBridge.shape P k by unfold MixedBridge.shape; omega)
    (hc P k _ (by omega) (by omega))

set_option exponentiation.threshold 640 in
theorem polynomial : ∃ e, ∀ m P k,
    inputs m P (k+1) + totalN m P k ≤ (inputs m P (k+1) + 2)^e := by
  obtain ⟨c,hc⟩ := precision_bound
  have lane := pairBitsN_poly (poly_power c) (poly_power 612)
  obtain ⟨e,he⟩ := (poly_power 612).add (tableN_poly (poly_power 24) lane)
  refine ⟨e, ?_⟩
  intro m P k
  rw [totalN, ← Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add (MixedInput.budget_poly m P (k+1)) ?_) (he _)
  rw [staticN]
  split
  · exact Nat.le_add_right _ _
  next hz =>
    have hp := Nat.pos_of_ne_zero hz
    have hv := (Bounds.nonempty m (k+1) hp).2.2.vars.poly
    exact table_mono (Nat.le_trans (Nat.le_add_right _ 2) hv)
      (pair_mono (hc m P k hp) (MixedProbe.cost_le m P (k+1)))

theorem staticD_log (m P k : Nat) : staticD m P k ≤ 288 * sizeBits (inputs m P (k+1)) := by
  rw [staticD]
  split
  · exact Nat.zero_le _
  · exact MixedProbe.delay_le ..

theorem totalD_log2 (m P k : Nat) : totalD m P k ≤ 1440 * sizeBits (inputs m P (k+1)) ^ 2 := by
  have h := Nat.pow_le_pow_right (show 0 < sizeBits (inputs m P (k+1)) from Nat.succ_pos _)
    (by decide : 1 ≤ 2)
  rw [Nat.pow_one] at h
  have hf := MixedInput.latency_le m P (k+1)
  have hs := staticD_log m P k
  unfold totalD
  omega

#print axioms precision_bound
#print axioms polynomial
#print axioms staticD_log
#print axioms totalD_log2

end CCV.MixedStatic
