import CCV.MixedClear.Base

namespace CCV.MixedClear
open Sharing Series Words

variable {v : Trace} {ρ : Env} {s d w W k : Nat} {f : Nat → Bus} {g : Nat → Nat}

private theorem prod_congr {u : Nat → Nat} (h : ∀ i, i < k → u i = g i) :
    natProd k u = natProd k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [natProd_succ, natProd_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self _)]

/-- Unlike the full-width bound `w * k ≤ W`, this also permits wide inputs
    with small values. Intermediate products need only be correct modulo 2^W. -/
theorem prod_spec (t : Nat) (hf : ∀ i, i < k → U v ρ s d w (f i) (g i))
    (hk : k ≤ 2^t) (hw : w ≤ W) (hfit : natProd k g < 2^W) :
    Spec v s (prodB W t w k f) (prodN W t) (fun r =>
      U v ρ (s+prodN W t) (d+prodD W t) W r (natProd k g)) := by
  let a : Nat → Word := fun i => if hi : i < k then (hf i hi).choose else Expr.var
  have h (i : Nat) (hi : i < k) : Rep v ρ s d w (f i) (a i) ∧ val ρ w (a i) = g i := by
    dsimp only [a]
    rw [dite_eq_left hi]
    exact (hf i hi).choose_spec
  apply (prodWideB_spec (rounds (2*W)) (rounds (2*W)) t W (fun i hi => (h i hi).1)).map
  intro r hr
  refine ⟨_,hr,?_⟩
  have room := rounds_cover (2*W)
  rw [prodWide, val_prodTree ρ (Bits.adds room) (by omega) hk]
  refine Eq.trans (congrArg (· % 2^W) (prod_congr ?_)) (Nat.mod_eq_of_lt hfit)
  intro i hi
  simpa only [Wire.low_val, Nat.min_eq_left hw] using (h i hi).2

#print axioms prod_spec

end CCV.MixedClear
