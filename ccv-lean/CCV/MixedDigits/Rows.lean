import CCV.MixedDigits.UnaryTerms
import CCV.MixedDigits.SourceTerms
import CCV.MixedDigits.Layer

namespace CCV.MixedDigits
open MixedStatic MixedCoefficients MixedSeries MixedClear Slots.Mix Sharing
open MixedSchedule (pad)
open MixedBridge (precision)

variable {k z d W B l : Nat} {v : Trace} {ρ : Env}

/-- The program selecting the expression is independent of j, the digit index and
    the side of the fraction. In particular, it cannot inspect a power digit. -/
def rowTerm (w t c : Nat) (F : Field) : Option (Node (k+1)) → Term (k+1)
  | some (.src o) => match F with
    | .u => srcTerm o t c
    | _ => .zero
  | some (.un (.lin o) a) => match F with
    | .A r => unTerm o w t a c r
    | _ => .zero
  | some (.bin o a b) => match F with
    | .A r => binTerm o w t a b c r
    | _ => .zero
  | _ => .zero

theorem row_eval (j w t i c : Nat) (F : Field) (q : Option (Node (k+1))) :
    (rowTerm w t c F q).eval j = F.pick (staticRow j w t i c q) := by
  cases q with
  | none => cases F <;> rfl
  | some q =>
    cases q with
    | src o =>
      cases F with
      | u => exact srcTerm_eval o j w t i c
      | _ => cases o <;> rfl
    | un o a =>
      cases o with
      | inv => cases F <;> rfl
      | lin o =>
        cases F with
        | A r => exact unTerm_eval o j w t i a c r
        | _ => rfl
    | bin o a b =>
      cases F with
      | A r => exact binTerm_eval o j w t i a b c r
      | _ => rfl

def levels := 40

theorem row_valid (hn : 3 ≤ k+1) (j w t c : Nat) (F : Field) (q : Option (Node (k+1))) :
    Term.Valid j levels (rowTerm w t c F q) := by
  cases q with
  | none => exact .zero
  | some q =>
    cases q with
    | src o =>
      cases F with
      | u => exact (srcTerm_valid o j t c).mono (by decide)
      | _ => exact .zero
    | un o a =>
      cases o with
      | inv => exact .zero
      | lin o =>
        cases F with
        | A r => exact (unTerm_valid hn o j w t a c r).mono (by decide)
        | _ => exact .zero
    | bin o a b =>
      cases F with
      | A r => exact binTerm_valid hn o j w t a b c r
      | _ => exact .zero

theorem row_exact (j w t i c : Nat) (F : Field) (q : Option (Node (k+1))) :
    let x := (rowTerm w t c F q).eval j
    let y := F.pick (staticRow j w t i c q)
    x.num = y.num ∧ x.den = y.den ∧ ∀ B den l, digit B x den l = rowTest k B j w t i c F den l q := by
  simp [row_eval j w t i, rowTest]

def flat (P p : Nat) (F : Field) (q : Option (Node (k+1))) :=
  MixedTensor.onFlat (pad P) k (fun t _ c => rowTerm (pad P) t c F q) p

theorem flat_valid (hn : 3 ≤ k+1) (P j p : Nat) (F : Field) (q : Option (Node (k+1))) :
    Term.Valid j levels (flat P p F q) := row_valid hn j _ _ _ F q

theorem flat_query (P j p : Nat) (F : Field) (q : Option (Node (k+1))) (den : Bool) (l : Nat) :
    digit (precision P k) ((flat P p F q).eval j) den l = query P k j p F den l q := by
  unfold flat query MixedTensor.onFlat
  exact (row_exact j _ _ _ _ F q).2.2 _ den l

theorem entry_low {a : Port} {x : Fraction} (he : Entry v ρ z d W a x) (hw : B ≤ W)
    (den : Bool) (hl : l < B+2) : Bit v ρ z d (wire a den l) (.lit (digit B x den l)) := by
  have hh := Nat.add_le_add_right hw 2
  have ht := Nat.lt_of_lt_of_le hl hh
  cases den with
  | false =>
    obtain ⟨u,hu,heq⟩ := he.num
    have h := MixedSchedule.Boot.low_bit ρ u hl hh
    rw [heq] at h
    exact ⟨(hu l ht).lt, (hu l ht).eval.trans h, (hu l ht).depth⟩
  | true =>
    have h := entry_bit he true ht
    have hu (u : Nat) (h : l < u+2) : digit u x true l = x.den.testBit l := by
      change (BitVec.ofNat (u+2) x.den).toNat.testBit l = _
      rw [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and]
    rwa [hu W ht, ← hu B hl] at h

theorem row_emit (hn : 3 ≤ k+1) {a : Bank} {j : Nat} (ha : Ready v ρ z d W (k+1) j a)
    (hw : Term.limit (k+1) j levels ≤ W) (w t i c : Nat) (F : Field)
    (q : Option (Node (k+1))) :
    Spec v z (Term.emit W a levels (rowTerm w t c F q)) (Term.cost W (k+1) levels)
      (fun p => ∀ B, B ≤ W → ∀ den l, l < B+2 →
        Bit v ρ (z+Term.cost W (k+1) levels) (d+levels*Term.opD W (k+1)) (wire p den l)
          (.lit (rowTest k B j w t i c F den l q))) := by
  apply (Term.emit_spec hn hw ha (row_valid hn j w t c F q)).map
  intro p hp B hB den l hl
  rw [← (row_exact j w t i c F q).2.2]
  exact entry_low hp hB den hl

#print axioms row_exact
#print axioms row_valid
#print axioms row_emit
#print axioms entry_low
end CCV.MixedDigits
