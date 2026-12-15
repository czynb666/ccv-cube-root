import CCV.StageCursor.Operators
import CCV.Sharing.DivWiring

namespace CCV.DivCursor
open BuildCursor StageCursor IndexExpr
open Sharing (Bus ladderStepB)

theorem val_log {z i k : Nat} {K : E} (hK : val z i K = 2^k) : val z i K.log = k := by
  change (val z i K).log2 = k
  rw [hK]
  have hn := Nat.ne_of_gt (Nat.two_pow_pos k)
  have lo := (Nat.le_log2 hn).mpr (Nat.le_refl (2^k))
  have hi := (Nat.log2_lt hn).mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
  omega

/-- Count indices below the desired power of two, within the supplied span.
    Zero belongs even when the exponent is zero. -/
def powAt (K j : E) : E :=
  .sum K (.iteLt (.var 0) 1 1 (.iteLt (.log (.var 0)) j.wk 1 0))

private theorem count_lt (m n : Nat) :
    total (fun a => if a < m then 1 else 0) n = min n m := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih]; split <;> omega

theorem val_powAt {z i k : Nat} {K : E} (j : E) (hK : val z i K = 2^k)
    (hj : val z i j ≤ k) : val z i (powAt K j) = 2^(val z i j) := by
  let body : Wire := .iteLt (.var 0) 1 1 (.iteLt (.log (.var 0)) j.wk 1 0)
  have eval (a : Nat) : wireVal z i body a = if a < 2^(val z i j) then 1 else 0 := by
    change (if a < 1 then 1 else if a.log2 < wireVal z i j.wk a then 1 else 0) = _
    rw [BuildCursor.wk]
    by_cases h : a = 0
    · subst a
      rw [ite_eq_left (Nat.two_pow_pos _), ite_eq_left (Nat.zero_lt_one)]
    · simp only [ite_eq_right (by omega : ¬a < 1), Nat.log2_lt h]
  change total (fun a => wireVal z i body a) (val z i K) = _
  rw [funext eval, count_lt, hK, Nat.min_eq_right (Nat.pow_le_pow_right (by decide) hj)]

def step (a : Alu) (h t j : E) (p g : Wire) : Plan (Wire × Wire) :=
  chain (a.times h t p p) fun sq =>
  chain (a.unit t j) fun u =>
  chain (a.add h t u p) fun sum =>
  chain (a.times h t sum g) fun prod =>
  skip (sq, prod)

theorem step_models (a : Alu) {z i H : Nat} {h : E} (t j : E) {p P g G}
    (hh : val z i h = 2^H) (hp : BusOK z i p P) (hg : BusOK z i g G) :
    Models z i (Both (BusOK z i) (BusOK z i)) (step a h t j p g)
      (ladderStepB H (val z i t) (val z i j) P G) := by
  unfold step ladderStepB
  refine (a.times_models t hh hp hp).chain fun _ _ hs => ?_
  refine (a.unit_models t j).chain fun _ _ hu => ?_
  refine (a.add_models t hh hu hp).chain fun _ _ ha => ?_
  exact (a.times_models t hh ha hg).chain fun _ _ hm => skip_models ⟨hs, hm⟩

/-- A round can reconstruct both incoming buses by inspecting the previous
    round's layout. Its operand values and the shift do not affect the roots. -/
theorem step_out (H t j j' : Nat) (p g p' g' : Bus) (b : Nat) :
    (ladderStepB H t j p g b).out = (ladderStepB H t j' p' g' b).out := by
  simp only [ladderStepB, Sharing.seqB, Sharing.pureB, Sharing.timesB_size,
    Sharing.unitB_size, Sharing.addB_size]
  rfl

#print axioms val_powAt
#print axioms step_models
#print axioms step_out

end CCV.DivCursor
