import CCV.MixedInvRoute.Base
import CCV.MixedProbe.Base
import CCV.MixedBridge.Step

namespace CCV.MixedInvRoute
open MixedCoefficients MixedSeries MixedBridge
open MixedSchedule (pad)
open MixedInput (assembled)
open Encoding.Extra.Mixed (Data)
open Slots.Mix (Node)

variable {m P k a j t i c : Nat}

/-- A probe predicate on the actual decoded row. No permutation image is used. -/
def hit (a : Nat) : MixedProbe.Test k
  | some (.un .inv r) => decide (r = a)
  | _ => false

theorem hit_local (a : Nat) (x y : Fin (k+1)) : MixedProbe.Locality x y (hit a) :=
  fun _ _ _ _ _ => rfl

theorem hit_iff {n : Option (Node (k+1))} : hit a n = true ↔ n = some (.un .inv a) := by
  refine ⟨fun h => ?_, by rintro rfl; simp [hit]⟩
  cases n with
  | none => contradiction
  | some n =>
    cases n with
    | un o r =>
      cases o with
      | lin => contradiction
      | inv => rw [show r = a from of_decide_eq_true h]
    | _ => contradiction

def isInv : MixedProbe.Test k
  | some (.un .inv _) => true
  | _ => false

theorem isInv_iff {n : Option (Node (k+1))} :
    isInv n = true ↔ ∃ a, n = some (.un .inv a) := by
  refine ⟨fun h => ?_, by rintro ⟨_,rfl⟩; rfl⟩
  cases n with
  | none => contradiction
  | some n =>
    cases n with
    | un o r => cases o <;> first | exact ⟨r,rfl⟩ | contradiction
    | _ => contradiction

/-- The reference coefficients come from the original (unmasked) old tape. -/
def oldParent (hn : 3 ≤ k+1) (b : Data m P (k+1)) (j a : Nat) :=
  MixedCoefficients.load (MixedSchedule.bits P (k+1)) (rowWords (realTape hn b j) a)

def target (hn : 3 ≤ k+1) (b : Data m P (k+1)) (j t i c : Nat) (q : Col) : Fraction :=
  let n := (assembled b)[i]?
  if isInv n then q.read (row j (oldParent hn b j) (pad P) t i c n) else fzero

variable {hn : 3 ≤ k+1} {b : Data m P (k+1)} {q : Col}

theorem target_inv (h : (assembled b)[i]? = some (.un .inv a)) :
    target hn b j t i c q =
      q.read (row j (oldParent hn b j) (pad P) t i c (some (.un .inv a))) := by
  simp only [target, h, isInv, ite_true]

theorem target_other (h : ∀ a, (assembled b)[i]? ≠ some (.un .inv a)) :
    target hn b j t i c q = fzero := by
  exact ite_eq_right (fun he => (not_exists.mpr h) (isInv_iff.mp he))

theorem target_empty {b : Data m 0 (k+1)} : target hn b j t i c q = fzero := by
  apply target_other
  simp [assembled]

#print axioms hit_iff
#print axioms hit_local
#print axioms target_inv
#print axioms target_other
#print axioms target_empty

end CCV.MixedInvRoute
