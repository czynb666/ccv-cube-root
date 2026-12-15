import CCV.MixedClear.Layered

namespace CCV.MixedClear.Checks
open Sharing MixedSeries MixedBridge

theorem empty (m b : Nat) (hm : 0 < m) (R : System Fraction) :
    tape 0 b R = [] ∧ busValue (layered m 0 b) [] (width 0 b) (layeredOut m 0 b).1 = 1 := by
  have ht : tape 0 b R = [] := List.eq_nil_of_length_eq_zero (by rw [tape_length]; simp [inputN])
  have hs : SmallInput 0 b R := by constructor <;> intro i hi <;> omega
  let F : System Rat := ⟨fun _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩
  have hr : Presents 0 R F := by constructor <;> intro i hi <;> omega
  have ho : Ordered m 0 F := by refine ⟨hm,?_,?_⟩ <;> intro i hi <;> omega
  have h := (layered_correct hs hr ho).value
  rw [ht, common, Words.natProd_zero] at h
  exact ⟨ht,h⟩

/-- x₀ = ±2/4; x₁ = (2/2)x₀ + (2/4)x₀². Both signs share every gate. -/
def data (neg : Bool) : System Fraction where
  u i := if i = 0 then ⟨if neg then -2 else 2,4⟩ else ⟨0,1⟩
  A i j := if i = 1 ∧ j = 0 then ⟨2,2⟩ else ⟨0,1⟩
  Q i j k := if i = 1 ∧ j = 0 ∧ k = 0 then ⟨2,4⟩ else ⟨0,1⟩

def model (neg : Bool) : System Rat where
  u i := if i = 0 then (if neg then -1/2 else 1/2) else 0
  A i j := if i = 1 ∧ j = 0 then 1 else 0
  Q i j k := if i = 1 ∧ j = 0 ∧ k = 0 then 1/2 else 0

private theorem small (neg : Bool) : SmallInput 2 2 (data neg) := by
  constructor <;> intros <;> dsimp only [data] <;> split <;> cases neg <;>
    unfold ShortEntry <;> decide +kernel

private theorem represents (neg : Bool) : Presents 2 (data neg) (model neg) := by
  constructor <;> intros <;> dsimp only [data, model] <;> split <;> cases neg <;>
    unfold Represents <;> decide +kernel

private theorem ordered (neg : Bool) : Ordered 1 2 (model neg) := by
  refine ⟨Nat.zero_lt_one,?_,?_⟩
  · intro i _ j _ h
    dsimp only [model] at h
    split at h <;> first | contradiction | omega
  · intro i _ j _ k _ h
    dsimp only [model] at h
    split at h
    next he => obtain ⟨rfl,rfl,rfl⟩ := he; decide
    next => contradiction

def observed (neg : Bool) : Nat × Int × Int :=
  let C := layered 1 2 2
  let xs := tape 2 2 (data neg)
  let a := layeredOut 1 2 2
  let W := width 2 2
  (busValue C xs W a.1, signedAt C xs W (a.2 0), signedAt C xs W (a.2 1))

private theorem observed_eq (neg : Bool) :
    let y := solve 1 2 (integer 1 2 (data neg))
    observed neg = (common 2 (data neg),y 0,y 1) := by
  have h := layered_correct (small neg) (represents neg) (ordered neg)
  dsimp only [observed]
  rw [h.value,(h.vec 0 (by decide)).value,(h.vec 1 (by decide)).value]

/-- The second output is scaled by 32³; the first is scaled by 32. -/
theorem unreduced : observed true = (32,-16,-12288) ∧ observed false = (32,16,20480) := by
  rw [observed_eq,observed_eq]
  decide +kernel

#print axioms empty
#print axioms unreduced

end CCV.MixedClear.Checks
