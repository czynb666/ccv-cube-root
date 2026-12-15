import CCV.Spin.ConeFork

namespace CCV.Spin.Cone

open CCV.Four CCV.Model

variable {n : Nat} {u : Wire n}

theorem proj_dual (s : Plane n) : hat (proj s.dual) = sub (scalar 1) (proj s) := by
  cases s with
  | bot => rw [Plane.dual, proj, proj, hat_scalar, sub_scalar]; congr 1; grind
  | atom i => exact (compl_P i).symm
  | top => rw [Plane.dual, proj, proj, hat_scalar, sub_scalar, Rat.sub_self]

theorem initial_C (hn : 2 ≤ n) (s : Plane n) : wireC (Wire.initial s) = proj s := by
  cases s with
  | bot => rfl
  | atom i => exact scl_one _
  | top => exact C_uniform hn 1

theorem initial_D (hn : 2 ≤ n) (s : Plane n) :
    wireD (Wire.initial s) = scl (sigma n)⁻¹ (sub (scalar 1) (proj s)) := by
  rw [← proj_dual]
  cases s <;> simp only [Wire.initial, wireD, dualValue, Plane.dual, proj, hat_scalar, hat_P,
    D_uniform hn, scl_scalar, Rat.mul_one, Rat.mul_zero, Rat.div_def, Rat.one_mul]

theorem value_bump (hn : 2 ≤ n) (t : Rat) (p : Dir n) :
    value (p.bump t) = add (value p) (scl t (proj p.tag)) := by
  cases p with
  | empty => simp only [Dir.bump, value, Dir.tag, proj, scl_scalar, Rat.mul_zero, add_scalar,
      Rat.zero_add]
  | atom i x => exact Mat.ext (Rat.add_mul ..) (fun _ => Rat.add_mul ..)
  | full w => simp only [Dir.bump, value, Dir.tag, proj, C_charge hn, scl_scalar, Rat.mul_one]

theorem dualValue_bump (hn : 2 ≤ n) (t : Rat) (p : Dir n) :
    dualValue (p.bump t) = add (dualValue p) (scl t (hat (proj p.tag))) := by
  cases p with
  | empty => simp only [Dir.bump, dualValue, Dir.tag, proj, hat_scalar, scl_scalar,
      Rat.mul_zero, add_scalar, Rat.zero_add]
  | atom i x => exact Mat.ext (Rat.add_mul ..) (fun _ => Rat.add_mul ..)
  | full w => simp only [Dir.bump, dualValue, Dir.tag, proj, hat_scalar, D_charge hn,
      scl_scalar, Rat.mul_one]

theorem correct_C (hn : 2 ≤ n) (u : Wire n) :
    wireC u.correct = add (wireC u) (proj u.tag) := by
  simp only [wireC, Wire.correct, value_bump hn, scl_one, Wire.tag]

theorem correct_D (hn : 2 ≤ n) (hu : u.Valid) :
    wireD u.correct = add (wireD u) (scl (sigma n)⁻¹ (sub (scalar 1) (proj u.tag))) := by
  simp only [wireD, Wire.correct, dualValue_bump hn, hu.paired, proj_dual, Wire.tag,
    Rat.div_def, Rat.one_mul]

theorem dual_C (u : Wire n) : wireC u.dual = hat (wireD u) := (hat_dualValue u.neg).symm
theorem dual_D (u : Wire n) : wireD u.dual = hat (wireC u) := (hat_value u.pos).symm

theorem pack (i j : Fin n) (p q : Bool) (x y : Rat) :
    (wireC (Wire.pack i j p q x y), wireD (Wire.pack i j p q x y)) =
      match p, q with
      | true, true => (scl (sigma n)⁻¹ (add (scl y (Q i)) (scl x (Q j))), scalar 0)
      | false, false => (scalar 0, scl (sigma n)⁻¹ (add (scl x (P i)) (scl y (P j))))
      | true, false => (scl x (P i), scl y (Q i))
      | false, true => (scl y (P j), scl x (Q j)) := by
  cases p <;> cases q <;> simp only [Wire.pack, wireC, wireD, value, dualValue, C_packed, D_packed]

def splitLosses (i : Fin n) (s : Plane n) (A B : Mat n) : Rat × Rat :=
  match s with
  | .top => (ellP i A, sigma n * det A / ellP i A)
  | .bot => (sigma n * det B / ellQ i B, ellQ i B)
  | .atom j => if i = j then (ellP j A, ellQ j B) else (ellQ j B, ellP j A)

theorem split_losses (hn : 2 ≤ n) (hu : u.Valid) (i : Fin n) :
    splitLosses i u.tag (wireC u) (wireD u) = u.splitLosses i := by
  obtain ⟨p, q⟩ := u
  have h := hu.paired
  cases p <;> cases q <;> simp [Dir.tag, Plane.dual] at h
  · simp only [splitLosses, Wire.tag, Dir.tag, wireD, dualValue, sigma_det_D hn, ellQ_D hn,
      Wire.splitLosses]
  · subst_vars
    simp only [splitLosses, Wire.tag, Dir.tag, wireC, wireD, value, dualValue, ellP_scl,
      ellQ_scl, ellP_P hn, ellQ_Q hn, Rat.mul_one, Wire.splitLosses]
  · simp only [splitLosses, Wire.tag, Dir.tag, wireC, value, sigma_det_C hn, ellP_C hn,
      Wire.splitLosses]

theorem split_conserved (hn : 2 ≤ n) (hu : u.Valid) (i : Fin n) :
    Conserved (losses u.tag (wireC u) (wireD u))
      [(splitLosses i u.tag (wireC u) (wireD u)).1, (splitLosses i u.tag (wireC u) (wireD u)).2] := by
  rw [wire_losses hn hu, split_losses hn hu]; exact Wire.split_spec hu i

variable {f : Fin n → Fin n}

private theorem push_ext (hf : AtomPermutation f) {A B : Mat n}
    (ha : A.a = B.a) (hz : ∀ i, A.z (f i) = B.z i) : A = ⟨B.a, push f B.z⟩ := by
  refine Mat.ext ha ?_
  intro j
  obtain ⟨i, rfl⟩ := hf.2 j
  exact (hz i).trans (push_apply hf.1 B.z i).symm

private theorem normal_apply (hf : AtomPermutation f) (i j : Fin n) :
    normal (f i) (f j) = normal i j := by
  have e : f j = f i ↔ j = i := ⟨fun h => hf.1 h, congrArg f⟩
  simp only [normal, spike, e]

theorem C_push (hf : AtomPermutation f) (w : Z n) :
    C (push f w) = ⟨(C w).a, push f (C w).z⟩ := by
  apply push_ext hf
  · rw [C_a, mass_push, C_a]
  · intro i; rw [C_z, mass_push, push_apply hf.1, C_z]

theorem D_push (hf : AtomPermutation f) (w : Z n) :
    D (push f w) = ⟨(D w).a, push f (D w).z⟩ := by
  apply push_ext hf
  · rw [D_a, mass_push, D_a]
  · intro i; rw [D_z, mass_push, push_apply hf.1, D_z]

theorem relabel_C (hf : AtomPermutation f) (u : Wire n) :
    wireC (u.relabel f) = ⟨(wireC u).a, push f (wireC u).z⟩ := by
  change value (u.pos.relabel f) = ⟨(value u.pos).a, push f (value u.pos).z⟩
  cases u.pos with
  | empty => exact push_ext hf rfl fun _ => rfl
  | atom i x =>
    refine push_ext hf rfl ?_
    intro j; simp only [Dir.relabel, value, scl, P, scale, normal_apply hf]
  | full w => exact C_push hf w

theorem relabel_D (hf : AtomPermutation f) (u : Wire n) :
    wireD (u.relabel f) = ⟨(wireD u).a, push f (wireD u).z⟩ := by
  change dualValue (u.neg.relabel f) = ⟨(dualValue u.neg).a, push f (dualValue u.neg).z⟩
  cases u.neg with
  | empty => exact push_ext hf rfl fun _ => rfl
  | atom i x =>
    refine push_ext hf rfl ?_
    intro j; simp only [Dir.relabel, dualValue, scl, Q, hat, P, scale, normal_apply hf]
  | full w => exact D_push hf w

#print axioms initial_C
#print axioms initial_D
#print axioms correct_C
#print axioms correct_D
#print axioms dual_C
#print axioms dual_D
#print axioms pack
#print axioms split_losses
#print axioms split_conserved
#print axioms relabel_C
#print axioms relabel_D

end CCV.Spin.Cone
