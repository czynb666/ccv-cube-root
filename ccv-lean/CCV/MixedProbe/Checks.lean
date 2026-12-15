import CCV.MixedProbe.Graph
import CCV.MixedInput.Checks

namespace CCV.MixedProbe.Checks

open MixedInput (assembled assembled_eq)
open MixedInput.Checks (sample buses read_sample legal)

def images (x y s t : Fin 3) : Test 2
  | some (.un (.lin (.perm τ)) _) => decide (τ x = s ∧ τ y = t)
  | _ => false

theorem images_local (x y s t : Fin 3) : Locality x y (images x y s t) := by
  intro a τ σ hx hy
  simp only [images, hx, hy]

def loaded : Test 2
  | some (.bin (.seed (.bit c)) _ _) => c
  | _ => false

theorem reads_input (c : Bool) :
    (graph 1 10 2 0 0 loaded).eval (List.ofFn (sample c).bits) (pin 1 10 3) = c := by
  have hf : Locality 0 0 loaded := fun _ _ _ _ _ => rfl
  rw [graph_eval (buses c).1 hf, assembled_eq (read_sample c) legal]
  simp only [sample, Encoding.Extra.Mixed.encode, Encoding.Extra.input_pack]
  cases c <;> decide +kernel

/-- The permutation at physical row 13 is the cyclic shift on three atoms.
    This also tests repeated positions and negative answers. -/
theorem reads_images (c : Bool) (x y s t : Fin 3) :
    (graph 1 10 13 x y (images x y s t)).eval (List.ofFn (sample c).bits) (pin 1 10 3) =
      decide (x + 1 = s ∧ y + 1 = t) := by
  rw [graph_eval (buses c).1 (images_local x y s t), assembled_eq (read_sample c) legal]
  simp only [sample, Encoding.Extra.Mixed.encode, Encoding.Extra.input_pack]
  cases c <;> rfl

def vacant : Test 2 := Option.isNone

theorem padding (c : Bool) (i : Nat) (hi : 55 ≤ i) :
    (graph 1 10 i 0 0 vacant).eval (List.ofFn (sample c).bits) (pin 1 10 3) = true := by
  have hf : Locality 0 0 vacant := fun _ _ _ _ _ => rfl
  have len : (assembled (sample c)).length = 55 := by
    rw [assembled_eq (read_sample c) legal, ← (MixedInput.totals (read_sample c)).2]
    exact (buses c).2.2.2.1
  rw [graph_eval (buses c).1 hf, List.getElem?_eq_none (by omega)]
  rfl

#print axioms reads_input
#print axioms reads_images
#print axioms padding

end CCV.MixedProbe.Checks
