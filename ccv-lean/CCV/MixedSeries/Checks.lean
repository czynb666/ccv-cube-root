import CCV.MixedSeries.Backscale

namespace CCV.MixedSeries.Checks
open Series

/-- Equal legs at order two; two differently weighted orientations at order three. -/
def exampleSystem : System Rat where
  u i := if i = 0 then 1/2 else 0
  A _ _ := 0
  Q i j k := if i = 1 ∧ j = 0 ∧ k = 0 then -1 else
    if i = 2 ∧ j = 0 ∧ k = 1 then 1 else if i = 2 ∧ j = 1 ∧ k = 0 then 2 else 0

def witness : Seq
  | 0 => 1/2
  | 1 => -1/4
  | 2 => -3/8
  | _ => 0

theorem support : Ordered 1 3 exampleSystem := by
  refine ⟨Nat.zero_lt_one,fun _ _ _ _ he => False.elim (he rfl),?_⟩
  intro i hi j hj k hk h
  simp only [exampleSystem,level,Nat.div_one] at h ⊢
  split at h
  · omega
  split at h
  · omega
  split at h
  · omega
  · exact False.elim (h rfl)

theorem coefficients : Solution 3 exampleSystem witness := by
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide +kernel

theorem third : read 1 3 (present exampleSystem) 2 = -3/8 :=
  recover support coefficients (by decide)

theorem rounded :
    let R := present exampleSystem
    advance 1 3 (common 3 R) 16 (solve 1 3 (integer 1 3 R)) (fun _ => -8) 0 = -7 := by
  intro R
  have he := advance_eq (L := 3) (m := 1) (R := R) (g := 16) (j := 0) (v := fun _ => -8)
    (y := fun _ => -1/2) (present_eq _ _) support coefficients (by decide)
    (by constructor <;> decide +kernel)
  rw [he]; decide +kernel

#print axioms third
#print axioms rounded

end CCV.MixedSeries.Checks
