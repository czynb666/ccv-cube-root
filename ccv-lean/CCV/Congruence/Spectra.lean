import CCV.Congruence.Network
import CCV.Slots.Relative

namespace CCV.Congruence

open CCV.Ball CCV.Spin CCV.Model CCV.Lift CCV.Lift.Mixed
open CCV.Slots (Budget)
open CCV.Slots.Mix (Legal Spectra exactAt scale Stage Residual)

variable {n i j h m L g : Nat} {x : Nat → Bool} {gs : List (Gate n)}
    {s : Store (Val n)} {r D e : Rat}

theorem slots_legal (hn : 3 ≤ n) (ok : run x gs = some s) : Legal (net x gs).rows := by
  intro i row hi
  have h := (compiled_linear hn ok hi).1
  cases row with
  | src | bin => trivial
  | un a j =>
    cases a with
    | inv => trivial
    | lin a => cases a <;> exact h

theorem slots_value (hn : 3 ≤ n) (ok : run x gs = some s) (r : Rat)
    (hi : i < (net x gs).rows.length) :
    exactAt hn r (net x gs).rows i = exactRow hn x gs r i := by
  have ht := (wiring ok).1
  exact Option.some.inj ((Slots.Mix.read_exact hn r ht hi).symm.trans
    (value_read (tensorRep hn) r ht hi))

theorem slots_spectra (hn : 3 ≤ n) (ok : run x gs = some s) (hr : 1 ≤ r)
    (hD : 4*r ≤ D) : Spectra hn r (net x gs).rows D := by
  intro i hi
  rw [slots_value hn ok r hi]
  have h := compiled_window hn ok hr hD hi
  exact ⟨h.lower, h.upper⟩

theorem unit_spectra (hn : 3 ≤ n) (ok : run x gs = some s) :
    Spectra hn 1 (net x gs).rows 4 := slots_spectra hn ok Rat.le_refl (by decide +kernel)

theorem uniform_spectra (hn : 3 ≤ n) (ok : run x gs = some s) (hj : j ≤ h) :
    Spectra hn (scale j) (net x gs).rows (2^(h+2)) :=
  Slots.Mix.spectra_at (wiring ok).1 (slots_legal hn ok) (unit_spectra hn ok) hj

/-- The full interval of admissible rational scales, not just the grid. -/
theorem uniform_window (hn : 3 ≤ n) (ok : run x gs = some s)
    (hr : 1 ≤ r) (hc : r ≤ (9/8 : Rat)^h) (hi : i < (net x gs).rows.length) :
    let T := tensorRep hn
    let A := exactRow hn x gs r i
    let D : Rat := 2^(h+2)
    T.PD A ∧ InvPair (T.op A) (T.op (inv A)) ∧ Window T D A ∧ Window T D (inv A) := by
  have hh : r ≤ (2 : Rat)^h := Rat.le_trans hc (Slots.Mix.scale_bounds h).2
  have cap : 4*r ≤ (2 : Rat)^(h+2) := by rw [Rat.pow_succ, Rat.pow_succ]; grind
  have hd : (0 : Rat) < 2^(h+2) := Rat.pow_pos (by decide)
  have hw := compiled_window hn ok hr cap hi
  exact ⟨hw.pd hd, (tensorRep hn).inv_pair_of_pd (hw.pd hd), hw, hw.inverse hd⟩

theorem compiled_stage (hn : 3 ≤ m+1) {gs : List (Gate (m+1))} {s : Store (Val (m+1))}
    (ok : run x gs = some s) (hj : j ≤ h) {y : Nat → Coordinates.Data m}
    (p : Budget (net x gs).rows.length L m g (2^(h+2)) e)
    (hy : Residual hn (scale j) (net x gs).rows y e) :
    Stage hn (scale j) (net x gs).rows y L g (2^(h+2)) e :=
  ⟨(wiring ok).1, slots_legal hn ok, by have := (Slots.Mix.scale_bounds j).1; grind,
    p, uniform_spectra hn ok hj, hy⟩

#print axioms slots_legal
#print axioms slots_value
#print axioms slots_spectra
#print axioms unit_spectra
#print axioms uniform_spectra
#print axioms uniform_window
#print axioms compiled_stage

end CCV.Congruence
