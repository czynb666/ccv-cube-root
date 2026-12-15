import CCV.Spin.Split
import CCV.Spin.Tensor
import CCV.Lift.Planes

namespace CCV.Spin.Mixed

open CCV.Ball CCV.Model CCV.Lift.Mixed

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {r : Rat}

theorem laws (hn : 3 ≤ n) (hr : 1 ≤ r) : Laws (ops R) (scalar r) := by
  have hn2 : 2 ≤ n := by omega
  have hp : 0 < r := by grind
  refine {
    toComparisonLaws := comparison_laws R hn2 hp
    atoms := hn
    radius := pos_scalar R hp
    scale := (scalar_le R).mpr hr
    slots := slot_laws R hn
    bit_neg := ?_
    bit_proj := ?_
    full := ?_
    empty := ?_
    pos_pd := ?_
    seed := seed R hn2 hp
    relabel := perm_dirs R hn2
    dual := dual_dirs R hn2
    pack := pack R hn2 hp
    split := fun i {_ _ _} ht hc ha h => split_gate R hn2 hp i ht hc ha h }
  · intro b
    change scl (inv (scalar (n := n) r)).a (scalar 1) = inv (scalar r)
    rw [inv_scalar, scl_scalar, Rat.mul_one]; rfl
  · intro b; cases b
    · exact compl_zero.symm
    · exact compl_one.symm
  · intro t A B
    change R.LE (compress (scalar 1) A) (scl t.a B) ↔ R.LE A (scl t.a B)
    rw [compress_one]
  · intro t A
    change R.LE (compress (scalar 0) A) (scl t.a (scalar 0))
    rw [compress_zero, scl_scalar, Rat.mul_zero]; exact R.le_refl _
  · intro A h
    obtain ⟨t, ht, rfl⟩ := (positive_iff R).mp h
    exact (pd_iff R hn2).mpr (R.scalar_pd ht)

theorem angles (hn : 2 ≤ n) : Angles (ops R) where
  zero := by
    change R.LE (add (scalar 0) (inv (scalar 8))) (inv (scalar 4))
    rw [inv_scalar, inv_scalar, add_scalar, scalar_le]; decide +kernel
  one := by
    change ¬ R.LE (scalar 1) (add (inv (scalar 4)) (inv (scalar 8)))
    rw [inv_scalar, inv_scalar, add_scalar, scalar_le]; decide +kernel
  sigma := by
    rw [sigma_eq R hn]
    change ¬ R.LE (scalar _) (add (inv (scalar 4)) (inv (scalar 8)))
    rw [inv_scalar, inv_scalar, add_scalar, scalar_le]
    have := half_lt_sigma hn; grind
  botP i := congrArg scalar (ellP_scalar i 0)
  botQ i := congrArg scalar (ellQ_scalar i 0)
  topQ i := congrArg scalar (ellQ_scalar i 1)
  sameP i := congrArg scalar (ellP_P hn i)
  sameQ i := congrArg scalar (ellQ_P hn i)
  diffQ i j h := (congrArg scalar (ellQ_P_ne hn h)).trans (sigma_eq R hn).symm

/-- The decision procedure only uses two rational comparisons, never a search
    through the vectors of the tensor representation. -/
abbrev decideLE : DecidableRel (ops R).le := fun _ _ => decidable_of_iff _ (R.le_iff).symm

end CCV.Spin.Mixed

namespace CCV.Spin

open CCV.Model CCV.Lift

variable {n : Nat} {r : Rat}

def model (hn : 3 ≤ n) : Mixed.Ops n (Mat n) := ops (concrete (by omega : 2 ≤ n))

theorem concrete_laws (hn : 3 ≤ n) (hr : 1 ≤ r) : Mixed.Laws (model hn) (scalar r) :=
  Spin.Mixed.laws (concrete (by omega)) hn hr

theorem concrete_angles (hn : 3 ≤ n) : Mixed.Angles (model hn) :=
  Spin.Mixed.angles (concrete (by omega)) (by omega)

instance modelDec (hn : 3 ≤ n) : DecidableRel (model hn).le :=
  Spin.Mixed.decideLE (concrete (by omega))

#print axioms concrete_laws
#print axioms concrete_angles
#print axioms modelDec

end CCV.Spin
