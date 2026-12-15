import CCV.MixedStatic.Base

namespace CCV.MixedStatic
open MixedCoefficients MixedSeries MixedTensor

variable {k : Nat}

/-- Every parent block starts at a multiple of its width. -/
theorem fparent_mod (P t a : Nat) (f : FMat (k+1) → Fraction) (r : Nat) :
    fparent P t a f r =
      if start P k t a ≤ r ∧ r < start P k t a + (k+1) then f (mbasis k (r % (k+1)))
      else fzero := by
  unfold fparent fblock
  split
  next hr =>
    have offset (d : Nat) (hd : d < k+1) : (d + start P k t a) % (k+1) = d := by
      rw [start, ← Nat.mul_assoc, ← Nat.add_mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
    have hm := offset (r - start P k t a) (by omega)
    rw [Nat.sub_add_cancel hr.1] at hm
    rw [hm]
  · rfl

private theorem basis_sum (c : Nat) {m : Nat} (hm : m ≤ k) :
    Series.isum m (freeAt (fun i : Fin k => if c = i.val+1 then (1 : Int) else 0)) =
      if 0 < c ∧ c ≤ m then 1 else 0 := by
  induction m with
  | zero => rw [Series.isum, ite_eq_right (show ¬ (0 < c ∧ c ≤ 0) by omega)]
  | succ m ih =>
    rw [Series.isum, ih (by omega), freeAt, dite_eq_left (show m < k from hm)]
    by_cases he : c = m+1
    · subst c; simp [show ¬ m+1 ≤ m by omega]
    · simp only [ite_eq_right he, Int.add_zero, show c ≤ m+1 ↔ c ≤ m by omega]

/-- The scalar column has no vector part. Otherwise the two entries are exactly
    `1/1` at the free coordinate and `-1/1` at the dependent coordinate. -/
theorem mbasis_z (r : Nat) (i : Fin (k+1)) :
    (mbasis k (r % (k+1))).z i =
      if r % (k+1) = 0 then fzero
      else if i = Fin.last k then fneg fone
      else if i = (Field.A r).probe k then fone else fzero := by
  have hc : r % (k+1) < k+1 := Nat.mod_lt r (Nat.succ_pos k)
  by_cases hi : i.val < k
  · have hl : i ≠ Fin.last k := fun h => (Nat.ne_of_lt hi) (congrArg Fin.val h)
    simp only [mbasis, load, dite_eq_left hi, ite_eq_right hl]
    by_cases hz : r % (k+1) = 0
    · simp only [hz, Nat.zero_ne_add_one, ite_false, ite_true]
      rfl
    · have he : i = (Field.A r).probe k ↔ r % (k+1) = i.val+1 := by
        rw [Fin.ext_iff]
        change i.val = r % (k+1) - 1 ↔ _
        omega
      simp only [ite_eq_right hz, he]
      split <;> rfl
  · have hl : i = Fin.last k := Fin.ext (by change i.val = k; omega)
    simp only [mbasis, load, dite_eq_right hi, ite_eq_left hl, basis_sum _ (Nat.le_refl k)]
    split <;> split <;> first | rfl | omega

/-- Compare summands before taking the fibre sum, even when both images coincide. -/
theorem relabel_basis (r : Nat) (τ σ : Fin (k+1) → Fin (k+1))
    (h : r % (k+1) ≠ 0 → τ ((Field.A r).probe k) = σ ((Field.A r).probe k) ∧
      τ (Fin.last k) = σ (Fin.last k)) :
    mrelabel τ (mbasis k (r % (k+1))) = mrelabel σ (mbasis k (r % (k+1))) := by
  unfold mrelabel
  apply congrArg (FMat.mk (n := k+1) _)
  funext j
  apply congrArg fsum
  funext i
  rw [mbasis_z]
  by_cases hz : r % (k+1) = 0
  · simp [hz, fspike]
  obtain ⟨hx, hy⟩ := h hz
  by_cases hl : i = Fin.last k
  · rw [hl, hy]
  by_cases hp : i = (Field.A r).probe k
  · rw [hp, hx]
  simp [hl, hp, fspike]

variable (F : Field) (j P t i c a : Nat) (τ σ : Fin (k+1) → Fin (k+1))
  (hx : τ (F.probe k) = σ (F.probe k)) (hy : τ (Fin.last k) = σ (Fin.last k))

include hx hy

theorem perm_fraction :
    F.pick (staticRow j P t i c (some (.un (.lin (.perm τ)) a))) =
    F.pick (staticRow j P t i c (some (.un (.lin (.perm σ)) a))) := by
  cases F with
  | u | Q => rfl
  | A r =>
    simp only [Field.pick, staticRow, stripInv, row, fparent_mod, mun]
    rw [relabel_basis r τ σ (fun _ => ⟨hx, hy⟩)]

theorem perm_num :
    (F.pick (staticRow j P t i c (some (.un (.lin (.perm τ)) a)))).num =
    (F.pick (staticRow j P t i c (some (.un (.lin (.perm σ)) a)))).num :=
  congrArg Fraction.num (perm_fraction F j P t i c a τ σ hx hy)

theorem perm_den :
    (F.pick (staticRow j P t i c (some (.un (.lin (.perm τ)) a)))).den =
    (F.pick (staticRow j P t i c (some (.un (.lin (.perm σ)) a)))).den :=
  congrArg Fraction.den (perm_fraction F j P t i c a τ σ hx hy)

#print axioms fparent_mod
#print axioms mbasis_z
#print axioms relabel_basis
#print axioms perm_fraction
#print axioms perm_num
#print axioms perm_den

end CCV.MixedStatic
