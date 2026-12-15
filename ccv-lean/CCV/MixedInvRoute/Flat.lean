import CCV.MixedInvRoute.Route

namespace CCV.MixedInvRoute
open Sharing MixedSchedule MixedSeries
open MixedTensor (onFlat onFlat_at start)
open MixedKernel (fractionSlice parent)
open MixedInput (inputs ok assembled)
open MixedCoefficients (row fzero FSlice)
open MixedClear (Entry Port)
open MixedBridge (precision realTape entries)
open Encoding.Extra.Mixed (Data)
open Slots.Mix (Node)

variable {m P k j t i c a : Nat} {rs : List (Node (k+1))} {f : Tape P (k+1)}

def Col.get {α : Type} (q : Col) (R : System α) (p : Nat) : α :=
  match q with
  | .A r => R.A p r
  | .Q r l => R.Q p r l

def rowIndex (P k p : Nat) := onFlat (pad P) k (fun _ i _ => i) p

/-- The inverse part of the actual fraction system. Rows are not renumbered. -/
def invSystem (P k j : Nat) (rs : List (Node (k+1))) (f : Tape P (k+1)) : System Fraction :=
  let R := entries P k j rs f
  let useRow := fun p => isInv rs[rowIndex P k p]?
  ⟨fun _ => fzero, fun p r => if useRow p then R.A p r else fzero,
    fun p r l => if useRow p then R.Q p r l else fzero⟩

theorem invSystem_u (p : Nat) : (invSystem P k j rs f).u p = fzero := rfl

theorem invSystem_inv (hi : i < pad P) (hc : c < k+1) (hr : rs[i]? = some (.un .inv a)) :
    fractionSlice (invSystem P k j rs f) (start (pad P) k t i + c) =
      fractionSlice (entries P k j rs f) (start (pad P) k t i + c) := by
  have hu := congrArg FSlice.u (MixedKernel.flat_eq (t := t) hi hc hr j f)
  change (entries P k j rs f).u (start (pad P) k t i + c) = fzero at hu
  simp only [fractionSlice, invSystem, rowIndex, onFlat_at _ hi hc, hr, isInv, ite_true, hu]

theorem invSystem_other (hi : i < pad P) (hc : c < k+1) (hr : ∀ a, rs[i]? ≠ some (.un .inv a)) :
    fractionSlice (invSystem P k j rs f) (start (pad P) k t i + c) = {} := by
  have h : ¬isInv rs[i]? = true := fun he => (not_exists.mpr hr) (isInv_iff.mp he)
  simp only [fractionSlice, invSystem, rowIndex, onFlat_at _ hi hc, ite_eq_right h]

/-- Only inverse rows have a quadratic term, including in the zero-padded system. -/
theorem invSystem_Q (p r l : Nat) :
    (invSystem P k j rs f).Q p r l = (entries P k j rs f).Q p r l := by
  let M := pad P * (k+1)
  change (if isInv rs[rowIndex P k p]? then _ else fzero) = _
  split
  · rfl
  next h =>
    change fzero = (row j (parent f) (pad P) (p/M) (rowIndex P k p) (p%M%(k+1))
      rs[rowIndex P k p]?).Q r l
    cases he : rs[rowIndex P k p]? with
    | none => rfl
    | some n =>
      cases n with
      | un o a => cases o <;> first | rfl | exact (h (isInv_iff.mpr ⟨a,he⟩)).elim
      | src o => cases o <;> rfl
      | bin => rfl

/-- Flat queries have the same gate count, delay and output addresses as
    the corresponding single-row queries. -/
def flatB (m P k : Nat) (raw : Bus) (panel : RowLayout.Grid) (src : Bus) (p : Nat) (q : Col) :=
  onFlat (pad P) k (fun t i c => routeB m P k t i c q raw panel src) p

@[simp] theorem flat_size (m P k : Nat) (raw : Bus) (panel : RowLayout.Grid) (src : Bus)
    (p : Nat) (q : Col) (s : Nat) :
    (flatB m P k raw panel src p q s).size = routeN m P k := route_size ..

theorem flat_out (m P k : Nat) (raw : Bus) (panel : RowLayout.Grid) (src : Bus)
    (p : Nat) (q : Col) (s : Nat) :
    (flatB m P k raw panel src p q s).out = routeOut m P k s := route_out ..

variable {v : Trace} {s d : Nat} {b : Data m P (k+1)} {raw src : Bus} {panel : RowLayout.Grid}

theorem flat_spec (hn : 3 ≤ k+1) (ha : ok b = true) (hj : j ≤ stages P)
    (hr : Rep v b.env s d (inputs m P (k+1)) raw Words.Expr.var)
    (hp : Route.PanelWires v b.env s d b panel)
    (hf : Route.TapeWires v b.env s d (realTape hn b j) src) (p : Nat) (q : Col) :
    Spec v s (flatB m P k raw panel src p q) (routeN m P k) (fun x =>
      Entry v b.env (s+routeN m P k) (d+routeD m P k) (precision P k) x
        (q.get (invSystem P k j (assembled b) (realTape hn b j)) p)) := by
  let M := pad P * (k+1)
  have h := route_spec hn ha hj hr hp hf (p/M) (rowIndex P k p) (p%M%(k+1)) q
  cases q <;> exact h

#print axioms invSystem_inv
#print axioms invSystem_other
#print axioms invSystem_Q
#print axioms flat_spec

end CCV.MixedInvRoute
