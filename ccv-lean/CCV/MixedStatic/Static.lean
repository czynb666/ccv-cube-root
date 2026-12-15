import CCV.MixedStatic.Base
import CCV.MixedBridge.IntegerTick

namespace CCV.MixedStatic
open MixedCoefficients MixedSeries MixedTensor Slots.Mix
open MixedSchedule (pad stages variables Tape)
open Spin.Coordinates (Data)

variable {k P j t i c a : Nat} {q : Option (Node (k+1))} {rs : List (Node (k+1))}

theorem stripInv_ne_inv (q : Option (Node (k+1))) (a : Nat) :
    stripInv q ≠ some (.un .inv a) := by
  cases q with
  | none => intro h; cases h
  | some u =>
    cases u with
    | un o => cases o <;> intro h <;> cases h
    | _ => intro h; cases h

/-- Equality of the actual fractions, without reducing their denominators. -/
theorem staticRow_eq (Y : Nat → FMat (k+1)) (h : ∀ a, q ≠ some (.un .inv a)) :
    staticRow j P t i c q = row j Y P t i c q := by
  cases q with
  | none => rfl
  | some u =>
    cases u with
    | src o => cases o <;> rfl
    | bin => rfl
    | un o a =>
      cases o with
      | lin => rfl
      | inv => exact (h a rfl).elim

theorem staticRow_inv (j P t i c a : Nat) :
    staticRow (k := k) j P t i c (some (.un .inv a)) = {} := rfl

theorem static_good_for (hn : 3 ≤ k+1) (hj : j ≤ stages P) (hi : i < pad P)
    (t c : Nat) (q : Option (Node (k+1))) (y : Nat → Data k) :
    GoodSlice (MixedBridge.precision P k) (staticRow j (pad P) t i c q)
      (coefficients hn (scale j) y (pad P) t i c (stripInv q)) := by
  unfold MixedBridge.precision entryBits staticRow
  apply good_row hn hj hi
  exact fun a h => (stripInv_ne_inv q a h).elim

theorem static_good (hn : 3 ≤ k+1) (hj : j ≤ stages P) (hi : i < pad P)
    (t c : Nat) (q : Option (Node (k+1))) :
    GoodSlice (MixedBridge.precision P k) (staticRow j (pad P) t i c q)
      (coefficients hn (scale j) (fun _ => (0, fun _ => 0)) (pad P) t i c (stripInv q)) :=
  static_good_for hn hj hi t c q _

def staticSystem (P k j : Nat) (rs : List (Node (k+1))) : System Fraction :=
  let f := onFlat (pad P) k fun t i c => staticRow j (pad P) t i c rs[i]?
  ⟨fun p => (f p).u, fun p => (f p).A, fun p => (f p).Q⟩

def fractionSlice (R : System Fraction) (p : Nat) : FSlice := ⟨R.u p, R.A p, R.Q p⟩

theorem staticSystem_at (hi : i < pad P) (hc : c < k+1) :
    fractionSlice (staticSystem P k j rs) (start (pad P) k t i + c) =
      staticRow j (pad P) t i c rs[i]? := by
  simp only [fractionSlice, staticSystem, onFlat_at _ hi hc]

theorem entries_at (v : Tape P (k+1)) (hi : i < pad P) (hc : c < k+1) :
    fractionSlice (MixedBridge.entries P k j rs v) (start (pad P) k t i + c) =
      row j (fun a => load (MixedSchedule.bits P (k+1)) (MixedBridge.rowWords v a))
        (pad P) t i c rs[i]? := by
  simp only [fractionSlice, MixedBridge.entries, fractions, entries, onFlat_at _ hi hc]

theorem staticSystem_eq_entries (v : Tape P (k+1)) (hi : i < pad P) (hc : c < k+1)
    (h : ∀ a, rs[i]? ≠ some (.un .inv a)) :
    fractionSlice (staticSystem P k j rs) (start (pad P) k t i + c) =
      fractionSlice (MixedBridge.entries P k j rs v) (start (pad P) k t i + c) := by
  rw [staticSystem_at hi hc, entries_at v hi hc, staticRow_eq _ h]

theorem staticSystem_inv (hi : i < pad P) (hc : c < k+1) (h : rs[i]? = some (.un .inv a)) :
    fractionSlice (staticSystem P k j rs) (start (pad P) k t i + c) = {} := by
  rw [staticSystem_at hi hc, h, staticRow_inv]

theorem staticSystem_pad (hi : i < pad P) (hc : c < k+1) (h : rs.length ≤ i) :
    fractionSlice (staticSystem P k j rs) (start (pad P) k t i + c) = {} := by
  rw [staticSystem_at hi hc, List.getElem?_eq_none h]
  rfl

theorem staticRow_Q_zero (q : Option (Node (k+1))) (r s : Nat) :
    (staticRow j P t i c q).Q r s = fzero := by
  cases q with
  | none => rfl
  | some u =>
    cases u with
    | src o => cases o <;> rfl
    | un o => cases o <;> rfl
    | bin => rfl

theorem staticSystem_Q_zero (p r s : Nat) : (staticSystem P k j rs).Q p r s = fzero := by
  simp only [staticSystem, onFlat, staticRow_Q_zero]

/-- Rational tensor of the retained rows, with no renumbering of parents. -/
def staticTensor (hn : 3 ≤ k+1) (P j : Nat) (rs : List (Node (k+1))) (y : Nat → Data k) :
    System Rat :=
  let f := onFlat (pad P) k fun t i c =>
    coefficients hn (scale j) y (pad P) t i c (stripInv rs[i]?)
  ⟨fun p => (f p).u, fun p => (f p).A, fun p => (f p).Q⟩

theorem staticTensor_at {hn : 3 ≤ k+1} {y : Nat → Data k} (hi : i < pad P) (hc : c < k+1) :
    slice (staticTensor hn P j rs y) (start (pad P) k t i + c) =
      coefficients hn (scale j) y (pad P) t i c (stripInv rs[i]?) := by
  simp only [slice, staticTensor, onFlat_at _ hi hc]

theorem staticTensor_eq_system {hn : 3 ≤ k+1} {y : Nat → Data k}
    (hi : i < pad P) (hc : c < k+1) (h : ∀ a, rs[i]? ≠ some (.un .inv a)) :
    slice (staticTensor hn P j rs y) (start (pad P) k t i + c) =
      slice (system hn (scale j) rs y (pad P)) (start (pad P) k t i + c) := by
  rw [staticTensor_at hi hc, system_at hi hc]
  unfold stripInv
  split
  · exact (h _ (by assumption)).elim
  · rfl

theorem staticSystem_good (hn : 3 ≤ k+1) (hj : j ≤ stages P) (rs : List (Node (k+1)))
    (y : Nat → Data k) (p : Nat) :
    GoodSlice (MixedBridge.precision P k) (fractionSlice (staticSystem P k j rs) p)
      (slice (staticTensor hn P j rs y) p) := by
  let m := pad P * (k+1)
  have hm : 0 < m := Nat.mul_pos (Nat.le_max_left 1 _) (Nat.succ_pos k)
  have hi : p % m / (k+1) < pad P := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr (Nat.mod_lt p hm)
  exact static_good_for hn hj hi (p / m) (p % m % (k+1)) rs[p % m / (k+1)]? y

/-- No stage invariant or topological assumption is needed for the static part. -/
theorem static_certify (hn : 3 ≤ k+1) (hj : j ≤ stages P) (rs : List (Node (k+1)))
    (y : Nat → Data k) :
    Presents (variables P (k+1)) (staticSystem P k j rs) (staticTensor hn P j rs y) ∧
      MixedBridge.SmallInput (variables P (k+1)) (MixedBridge.precision P k) (staticSystem P k j rs) := by
  have H := staticSystem_good hn hj rs y
  exact ⟨⟨fun p _ => (H p).u.rep, fun p _ r _ => ((H p).A r).rep,
          fun p _ r _ s _ => ((H p).Q r s).rep⟩,
         ⟨fun p _ => (H p).u.small, fun p _ r _ => ((H p).A r).small,
          fun p _ r _ s _ => ((H p).Q r s).small⟩⟩

#print axioms staticRow_eq
#print axioms staticRow_inv
#print axioms static_good
#print axioms staticSystem_at
#print axioms staticSystem_eq_entries
#print axioms staticSystem_inv
#print axioms staticSystem_pad
#print axioms staticSystem_Q_zero
#print axioms staticTensor_eq_system
#print axioms staticSystem_good
#print axioms static_certify

end CCV.MixedStatic
