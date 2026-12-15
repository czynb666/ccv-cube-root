import CCV.MixedStatic.Pins

namespace CCV.MixedStatic
open MixedCoefficients MixedSeries MixedSchedule MixedClear Sharing
open MixedBridge (precision)
open MixedTensor (start address_lt)
open MixedInput (assembled ok)
open Encoding.Extra.Mixed (Data)

variable {m P k j t i c a : Nat} {F : Field} {b : Data m P (k+1)}

/-- Directly on the original decoder: neither the old matrices nor any other
    table positions can change even the unreduced numerator or denominator. -/
theorem perm_row (F : Field) (j w t i c a : Nat) (Y Z : Nat → FMat (k+1))
    (τ σ : Fin (k+1) → Fin (k+1)) (hx : τ (F.probe k) = σ (F.probe k))
    (hy : τ (Fin.last k) = σ (Fin.last k)) :
    let x := F.pick (row j Y w t i c (some (.un (.lin (.perm τ)) a)))
    let y := F.pick (row j Z w t i c (some (.un (.lin (.perm σ)) a)))
    x = y ∧ x.num = y.num ∧ x.den = y.den ∧ ∀ B den l, digit B x den l = digit B y den l := by
  intro x y
  have he : x = y := perm_fraction F j w t i c a τ σ hx hy
  rw [he]
  exact ⟨rfl,rfl,rfl,fun _ _ _ => rfl⟩

theorem read_slice (R : System Fraction) (p : Nat) (F : Field) :
    F.read R p = F.pick (fractionSlice R p) := by
  cases F <;> rfl

theorem graph_row (hb : ok b = true) (hj : j ≤ stages P) (ht : t < degree P (k+1))
    (hi : i < pad P) (hc : c < k+1) (hf : F.InRange (variables P (k+1))) :
    let C := graph m P k j
    let p := start (pad P) k t i + c
    Entry (dagTrace C (List.ofFn b.bits)) b.env C.size (totalD m P k) (precision P k)
      (F.read (ports m P k) p) (F.pick (staticRow j (pad P) t i c (assembled b)[i]?)) := by
  have h := field_entry (graph_spec hb hj) (address_lt hi ht hc) hf
  rw [read_slice, staticSystem_at hi hc] at h
  exact h

/-- The full numerical tape is arbitrary and occurs only on the semantic side. -/
theorem graph_noninv (hb : ok b = true) (hj : j ≤ stages P) (ht : t < degree P (k+1))
    (hi : i < pad P) (hc : c < k+1) (hf : F.InRange (variables P (k+1)))
    (h : ∀ a, (assembled b)[i]? ≠ some (.un .inv a)) (old : Tape P (k+1)) :
    let C := graph m P k j
    let p := start (pad P) k t i + c
    Entry (dagTrace C (List.ofFn b.bits)) b.env C.size (totalD m P k) (precision P k)
      (F.read (ports m P k) p) (F.read (MixedBridge.entries P k j (assembled b) old) p) := by
  have he := field_entry (graph_spec hb hj) (address_lt hi ht hc) hf
  rw [read_slice, staticSystem_eq_entries old hi hc h, ← read_slice] at he
  exact he

theorem graph_inv (hb : ok b = true) (hj : j ≤ stages P) (ht : t < degree P (k+1))
    (hi : i < pad P) (hc : c < k+1) (hf : F.InRange (variables P (k+1)))
    (h : (assembled b)[i]? = some (.un .inv a)) :
    let C := graph m P k j
    let p := start (pad P) k t i + c
    Entry (dagTrace C (List.ofFn b.bits)) b.env C.size (totalD m P k) (precision P k)
      (F.read (ports m P k) p) fzero := by
  have he := graph_row hb hj ht hi hc hf
  dsimp only at he
  rw [h, staticRow_inv] at he
  cases F <;> exact he

#print axioms perm_row
#print axioms graph_row
#print axioms graph_noninv
#print axioms graph_inv

end CCV.MixedStatic
