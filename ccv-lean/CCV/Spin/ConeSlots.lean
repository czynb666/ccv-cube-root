import CCV.Spin.ConeMix
import CCV.Spin.Plane
import CCV.Four.Ports

namespace CCV.Spin

open CCV.Four CCV.Model

variable {n : Nat} {w v : Z n}

/-- The two losses read solely from a matrix and its compression functionals. -/
def coneSlots (ell : Fin n → Mat n → Rat) (A : Mat n) : List Rat :=
  let m := (List.finRange n).foldl (fun s i => if s ≤ ell i A then ell i A else s) 0
  [m, sigma n * det A / m]

private theorem fold_peak (f : Z n) (is : List (Fin n)) (x : Rat) (hx : 0 ≤ x) :
    is.foldl (fun s i => if s ≤ f i then f i else s) x =
      if x ≤ peak f is then peak f is else x := by
  induction is generalizing x with
  | nil => simp only [List.foldl_nil, peak]; grind
  | cons i is ih =>
    rw [List.foldl_cons, ih _ (by split <;> grind), peak]
    grind

private theorem fold_a (w : Z n) :
    (List.finRange n).foldl (fun s i => if s ≤ r w i then r w i else s) 0 = a w := by
  have h (is : List (Fin n)) : 0 ≤ peak (r w) is := by
    induction is with
    | nil => exact Rat.le_refl
    | cons i is ih => simp only [peak]; split <;> grind
  rw [fold_peak _ _ _ Rat.le_refl, ite_eq_left (h _), a]

theorem coneSlots_C (hn : 2 ≤ n) (w : Z n) : coneSlots ellP (C w) = slots w := by
  simp only [coneSlots, ellP_C hn, sigma_det_C hn, fold_a, slots, b]

theorem coneSlots_D (hn : 2 ≤ n) (w : Z n) : coneSlots ellQ (D w) = slots w := by
  simp only [coneSlots, ellQ_D hn, sigma_det_D hn, fold_a, slots, b]

theorem b_min_C (hn : 2 ≤ n) (hw : Full w) :
    (∀ i, b w ≤ sigma n / ellQ i (inv (C w))) ∧
      ∃ i, sigma n / ellQ i (inv (C w)) = b w := by
  simp only [split_inv_C hn]
  obtain ⟨i, hi⟩ := hw.exists_max
  exact ⟨hw.b_le_div, i, by rw [hi, b]⟩

theorem b_min_D (hn : 2 ≤ n) (hw : Full w) :
    (∀ i, b w ≤ sigma n / ellP i (inv (D w))) ∧
      ∃ i, sigma n / ellP i (inv (D w)) = b w := by
  simpa only [split_inv_D hn, split_inv_C hn] using b_min_C hn hw

theorem four_C (hn : 2 ≤ n) (hw : Full w) (hv : Full v) :
    Conserved (coneSlots ellP (C w) ++ coneSlots ellP (C v))
      (coneSlots ellP (add (C w) (C v)) ++
        coneSlots ellP (inv (add (inv (C w)) (inv (C v))))) := by
  rw [← C_plus, ← C_twoK hn hw hv]
  simpa only [coneSlots_C hn] using full_full hw hv

theorem four_D (hn : 2 ≤ n) (hw : Full w) (hv : Full v) :
    Conserved (coneSlots ellQ (D w) ++ coneSlots ellQ (D v))
      (coneSlots ellQ (add (D w) (D v)) ++
        coneSlots ellQ (inv (add (inv (D w)) (inv (D v))))) := by
  rw [← D_plus, ← D_twoK hn hw hv]
  simpa only [coneSlots_D hn] using full_full hw hv

namespace Cone

def proj : Plane n → Mat n
  | .bot => scalar 0
  | .atom i => P i
  | .top => scalar 1

def value : Dir n → Mat n
  | .empty => scalar 0
  | .atom i x => scl x (P i)
  | .full w => C w

def dualValue : Dir n → Mat n
  | .empty => scalar 0
  | .atom i x => scl x (Q i)
  | .full w => D w

def readSlots (ell : Fin n → Mat n → Rat) (s : Plane n) (A : Mat n) : List Rat :=
  match s with
  | .bot => []
  | .atom i => [ell i A]
  | .top => coneSlots ell A

def losses (s : Plane n) (A B : Mat n) : List Rat :=
  readSlots ellP s A ++ readSlots ellQ s.dual B

theorem hat_value (u : Dir n) : hat (value u) = dualValue u := by
  cases u with
  | empty => refine Mat.ext rfl ?_; intro i; exact (by decide : -(0 : Rat) = 0)
  | atom i x => refine Mat.ext rfl ?_; intro j; simp only [value, dualValue, hat, scl, scale, Q]; grind
  | full w => exact hat_C w

theorem hat_dualValue (u : Dir n) : hat (dualValue u) = value u := by
  rw [← hat_value]
  refine Mat.ext rfl ?_; intro i; simp only [hat]; grind

theorem value_centered (hn : 2 ≤ n) (u : Dir n) : Centered (value u) := by
  cases u with
  | empty => exact centered_scalar 0
  | atom i x => exact (centered_P i).scl x
  | full w => exact centered_C hn w

theorem dualValue_centered (hn : 2 ≤ n) (u : Dir n) : Centered (dualValue u) := by
  rw [← hat_value]; exact (value_centered hn u).hat

theorem value_slots (hn : 2 ≤ n) (u : Dir n) : readSlots ellP u.tag (value u) = u.losses := by
  cases u with
  | empty => rfl
  | atom i x => simp only [Dir.tag, readSlots, value, ellP_scl, ellP_P hn, Rat.mul_one, Dir.losses]
  | full w => exact coneSlots_C hn w

theorem dualValue_slots (hn : 2 ≤ n) (u : Dir n) :
    readSlots ellQ u.tag (dualValue u) = u.losses := by
  cases u with
  | empty => rfl
  | atom i x => simp only [Dir.tag, readSlots, dualValue, ellQ_scl, ellQ_Q hn, Rat.mul_one, Dir.losses]
  | full w => exact coneSlots_D hn w

def wireC (u : Wire n) : Mat n := value u.pos
def wireD (u : Wire n) : Mat n := dualValue u.neg

theorem wire_losses (hn : 2 ≤ n) {u : Wire n} (hu : u.Valid) :
    losses u.tag (wireC u) (wireD u) = u.losses := by
  rw [losses, Wire.tag, wireC, wireD, ← hu.paired, value_slots hn, dualValue_slots hn, Wire.losses]

end Cone

#print axioms coneSlots_C
#print axioms coneSlots_D
#print axioms b_min_C
#print axioms b_min_D
#print axioms four_C
#print axioms four_D
#print axioms Cone.wire_losses

end CCV.Spin
