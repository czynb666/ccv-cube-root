import CCV.Capacity.Boolean
import CCV.Capacity.Energy
import CCV.Prefix.Sweep

namespace CCV.Capacity

open CCV.Prefix

variable {M t c : Nat} {as : List Nat}

theorem allowed (hM : 8 ≤ M) (hf : Fits M t 5 c) : Allowed M t c :=
  ⟨Nat.le_of_lt (hf.lt_limit (Nat.le_refl _) (pow_two_gt hM)), energy hM hf⟩

theorem boolean_charge {a b : Nat} {u v : Bool} {ys : List Nat} (hM : 8 ≤ M)
    (h : ys.Perm [a + boolCut M (a-b) u v + 2, b - boolCut M (a-b) u v + 2]) :
    Charge M [a,b] ys := Charge.pair (allowed hM (boolCut_fits ..)) h

def cuts (M : Nat) : List Nat → List Nat
  | a :: b :: bs => cut M (a-b) 5 :: cuts M (b :: bs)
  | _ => []

theorem sweep_exists (hM : 8 ≤ M) (ha : 0 < as.length) :
    ∃ zs, Sweep M as (cuts M as) zs := by
  induction as with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil => exact ⟨[a], .single _⟩
    | cons b bs =>
      obtain ⟨zs, hs⟩ := ih (Nat.succ_pos _)
      cases zs with
      | nil => have := hs.lengths.2; simp at this
      | cons d ds =>
        rw [cuts]
        exact ⟨_, .cons hs (allowed hM (cut_fits ..))⟩

theorem edge_one_lt (hM : 8 ≤ M) (as : List Nat) : edge (cuts M as) 1 < 2*M := by
  match as with
  | [] | [_] => simp [edge, cuts]; omega
  | a::b::bs => simpa [edge, cuts] using (cut_spec (t := a-b) hM (Nat.le_refl 5)).2.2

/-- Exponent sums indexed by all `l`-subsets, keeping multiplicity and listing
the initial `l` positions first. -/
def selections : Nat → List Nat → List Nat
  | 0, _ => [0]
  | _+1, [] => []
  | l+1, a::as => (selections l as).map (a+·) ++ selections (l+1) as

def blade (as : List Nat) (l : Nat) := as[l-1]?.getD 0 - as[l]?.getD 0

/-- A proper selection other than the first loses at least the cut gap.
For a full selection there are no other monomials. -/
theorem selection_shape (M : Nat) (ord : as.Pairwise (· ≥ ·)) (small : as.length ≤ 4)
    {l : Nat} (hl : 0 < l) (hle : l ≤ as.length) :
    let A := (as.take l).sum
    let t := blade as l
    ∃ tail, selections l as = A :: tail ∧ tail.length ≤ 5 ∧
      (tail = [] ∨ (edge (cuts M as) l = cut M t 5 ∧ ∀ v ∈ tail, v+t ≤ A)) := by
  dsimp only
  cases as with
  | nil => simp at hle; omega
  | cons a as =>
    cases as with
    | nil =>
      have : l = 1 := by simp at hle; omega
      subst l; simp [selections]
    | cons b as =>
      cases as with
      | nil =>
        have : l = 1 ∨ l = 2 := by simp at hle; omega
        rcases this with rfl | rfl <;>
          simp [selections, blade, edge, cuts] at ord ⊢ <;> omega
      | cons c as =>
        cases as with
        | nil =>
          have : l = 1 ∨ l = 2 ∨ l = 3 := by simp at hle; omega
          rcases this with rfl | rfl | rfl <;>
            simp [selections, blade, edge, cuts, Nat.add_assoc] at ord ⊢ <;> omega
        | cons d as =>
          have : as = [] := by simpa using small
          subst as
          have : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by simp at hle; omega
          rcases this with rfl | rfl | rfl | rfl <;>
            simp [selections, blade, edge, cuts, Nat.add_assoc] at ord ⊢ <;> omega

#print axioms allowed
#print axioms boolean_charge
#print axioms sweep_exists
#print axioms selection_shape

end CCV.Capacity
