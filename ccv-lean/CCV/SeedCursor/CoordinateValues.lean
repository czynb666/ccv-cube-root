import CCV.SeedCursor.Cells
import CCV.SeedCursor.CoordinatePack

namespace CCV.SeedCursor.Coordinate
open Spin

/-- Outside the pack block, `k % 3` selects raw, shift, or reverse. -/
def scalarValue (n k : Nat) : Rat :=
  let b : Rat := if k < 6 then 1 else if k < 9 then Four.sigma n else
    if k < 12 then (1+1)⁻¹ else if k < 15 then 1+1 else
    if k < 21 then 1 else (Four.sigma n)⁻¹
  if k < 3 then (k : Rat) else if k % 3 < 1 then b else
    if k % 3 < 2 then b+1 else (b+1)⁻¹

def projValue (n t i : Nat) : Rat :=
  (1/2) * ((if t = i then 1 else 0) - 1 / (n : Rat))

def packValue (n c k i j : Nat) : Rat :=
  let z := projValue n (c-1) i + projValue n (c-1) j
  if k < 17 then (if c < 1 then (if k < 16 then 1 else 1+1) else z)
  else (3 + (if i = j then 0 else Four.sigma n))⁻¹ * (if c < 1 then 1+1 else -z)

def value (n c k i j : Nat) : Rat :=
  if k / 3 = 5 then packValue n c k i j else if c < 1 then scalarValue n k else 0

variable {n a : Nat}

private theorem scalar_mat (u : Cell n) (h : u.key / 3 ≠ 5) :
    u.mat = scalar (scalarValue n u.key) := by
  cases u <;> try cases ‹Lift.Mixed.Form n›
  all_goals simp [Cell.key, formKey, Cell.mat, Mixed.rawUnit, scalarValue,
    add_scalar, inv_scalar] at h ⊢
  rw [show (1 : Rat) + 1 = 2 by decide +kernel]

private theorem pack_key (u : Cell n) (h : u.key / 3 = 5) :
    ∃ i j, u = .raw (.pack i j) ∨ u = .shift (.pack i j) ∨ u = .reverse (.pack i j) := by
  cases u with
  | one | two => simp [Cell.key] at h
  | raw f => cases f <;> simp [Cell.key, formKey] at h <;> exact ⟨_, _, .inl rfl⟩
  | shift f => cases f <;> simp [Cell.key, formKey] at h <;> exact ⟨_, _, .inr (.inl rfl)⟩
  | reverse f => cases f <;> simp [Cell.key, formKey] at h <;> exact ⟨_, _, .inr (.inr rfl)⟩

private theorem congrRat (f : Rat → Rat → Rat) {p q r s : Rat} (h : p = q) (g : r = s) :
    f p r = f q s := by rw [h, g]

private theorem projValue_eq (i t : Fin n) : projValue n t.val i.val = (P i).z t := by
  simp only [projValue, P, Four.scale, normal, Four.spike, Fin.ext_iff]

private theorem packValue_eq (hn : 2 ≤ a+1) (u : Cell (a+1)) (c : Fin (a+1))
    {r s : Nat} (hk : u.key / 3 = 5) (hl : u.Labels r s) :
    packValue (a+1) c.val u.key r s = MixedSchedule.Boot.raw (some (Coordinates.encode u.mat)) c := by
  obtain ⟨i, j, hu⟩ := pack_key u hk
  let B := add (P i) (P j)
  let S := add B (scalar 1)
  have ha : B.a = 1 := by change (1/2 : Rat) + 1/2 = 1; grind
  have hv (t : Fin a) : projValue (a+1) t.val i.val + projValue (a+1) t.val j.val = B.z t.castSucc :=
    congrRat (· + ·) (projValue_eq i t.castSucc) (projValue_eq j t.castSucc)
  have hd : det S = 3 + (if i.val = j.val then 0 else Four.sigma (a+1)) := by
    simpa only [Fin.ext_iff] using det_shift_pack hn i j
  rcases hu with rfl | rfl | rfl
  all_goals
    change r = i.val ∧ s = j.val at hl
    rw [hl.1, hl.2]
    cases c using Fin.cases
  · exact ha.symm
  · exact hv _
  · exact congrArg (· + 1) ha.symm
  · exact (hv _).trans (Rat.add_zero _).symm
  · exact congrRat (· * ·) (congrArg (·⁻¹) hd.symm) (congrArg (· + 1) ha.symm)
  · exact congrRat (· * ·) (congrArg (·⁻¹) hd.symm)
      (congrArg (-·) ((hv _).trans (Rat.add_zero _).symm))

theorem value_eq (hn : 2 ≤ a+1) (u : Cell (a+1)) (c : Fin (a+1))
    {i j : Nat} (hl : u.Labels i j) :
    value (a+1) c.val u.key i j = MixedSchedule.Boot.raw (some (Coordinates.encode u.mat)) c := by
  unfold value
  split
  next h => exact packValue_eq hn u c h hl
  next h => rw [scalar_mat u h]; cases c using Fin.cases <;> rfl

#print axioms value_eq

end CCV.SeedCursor.Coordinate
