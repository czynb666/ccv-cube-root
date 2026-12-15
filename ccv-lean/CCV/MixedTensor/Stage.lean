import CCV.MixedTensor.Action
import CCV.MixedTensor.Order

namespace CCV.MixedTensor

open CCV.Spin.Coordinates CCV.Slots CCV.Slots.Mix CCV.MixedSeries CCV.Lift

variable {k L P g : Nat} {hn : 3 ≤ k+1} {r D e : Rat}
    {nodes : List (Node (k+1))} {y : Nat → Data k} {a : Nat → Table L k}

theorem solution (htop : Topo nodes) (he : Equations hn r nodes y a)
    (hP : 0 < P) (hp : nodes.length ≤ P) :
    Solution (L*(P*(k+1))) (system hn r nodes y P) (flat P nodes.length a) := by
  intro p h
  obtain ⟨t, i, c, ht, hi, hc, rfl⟩ := address_cases hP h
  rw [← eval_eq, system_at hi hc]
  by_cases hrow : i < nodes.length
  · have hq := List.getElem?_eq_getElem hrow
    have href (j : Nat) (hj : j ∈ nodes[i].refs) := Nat.lt_trans (htop i _ hq j hj) hrow
    have hz (j : Nat) (hj : j ∈ nodes[i].refs) : (a j).coeff 0 = decode (y j) :=
      (he j _ (List.getElem?_eq_getElem (href j hj))).1
    rw [flat_at a hrow hp hc, (he i _ hq).2 t ht, hq]
    exact (coefficients_eval hn r a hp ht hrow href hz c).symm
  · have hpad := Nat.le_of_not_lt hrow
    rw [flat_pad a hpad hi hc, List.getElem?_eq_none hpad, coefficients]
    exact (eval_source 0 _ _).symm

/-- The only numerical hypothesis is the existing stage invariant. In
    particular none of the positive-order coefficients are parameters of F. -/
theorem stage (H : Stage hn r nodes y L g D e) (hP : 0 < P) (hp : nodes.length ≤ P) :
    Ordered (P*(k+1)) (L*(P*(k+1))) (system hn r nodes y P) ∧
    Solution (L*(P*(k+1))) (system hn r nodes y P)
      (flat P nodes.length (tables hn r nodes y L)) :=
  ⟨ordered H.topo hP, solution H.topo H.equations hP hp⟩

#print axioms solution
#print axioms stage

end CCV.MixedTensor
