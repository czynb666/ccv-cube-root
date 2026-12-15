import CCV.Congruence.Core

namespace CCV.Congruence

open CCV.Spin CCV.Model

variable {n : Nat}

/-- Reflection in the hyperplane perpendicular to `v`, fixing the scalar part. -/
def reflect (v : Z n) (A : Mat n) : Mat n :=
  ⟨A.a, fun k => A.z k - (dot v v)⁻¹ * (2 * dot v A.z) * v k⟩

theorem kraus_reflect (hn : 2 ≤ n) (v : Z n) (hv : 0 < dot v v) :
    Kraus (concrete hn) (reflect v) := by
  let S : Mat n := ⟨0, v⟩
  have he : reflect v = fun A => scl (dot v v)⁻¹ (hat (compress S A)) := by
    funext A
    rw [compress_eq]
    have := Rat.mul_inv_cancel _ (Rat.ne_of_gt hv)
    apply Mat.ext
    · simp only [reflect, S, sub, scl, hat, det]; grind
    · intro k; simp only [reflect, S, sub, scl, hat, det, Four.scale]; grind
  rw [he]
  exact .scale (.comp (kraus_hat hn) (.sandwich S)) (Rat.le_of_lt (Rat.inv_pos.mpr hv))

private def pull (p : Fin n → Fin n) (A : Mat n) : Mat n := ⟨A.a, fun k => A.z (p k)⟩

private def transposition (i j k : Fin n) := if k = j then i else if k = i then j else k

private theorem kraus_transposition (hn : 2 ≤ n) (i j : Fin n) :
    Kraus (concrete hn) (pull (transposition i j)) := by
  by_cases hij : i = j
  · subst j
    have h : transposition i i = id := by funext k; unfold transposition id; grind
    rw [h]; exact .ident
  let v : Z n := fun k => normal i k - normal j k
  have ev (w : Z n) : dot v w = d n * (w i - w j) := by
    unfold v; rw [dot_sub_left, dot_normal, dot_normal]; grind
  have len : dot v v = 2 * d n := by
    rw [ev]
    simp only [v, normal, Four.spike, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    grind
  have pos := Rat.mul_pos (show (0 : Rat) < 2 by decide) (d_pos hn)
  have coeff (w : Z n) : (dot v v)⁻¹ * (2 * dot v w) = w i - w j := by
    rw [len, ev]
    have := Rat.mul_inv_cancel _ (Rat.ne_of_gt pos)
    grind
  have he : pull (transposition i j) = reflect v := by
    funext A
    refine Mat.ext rfl ?_; intro k
    simp only [pull, reflect, coeff]
    simp only [v, normal, Four.spike, transposition]
    grind
  rw [he]
  exact kraus_reflect hn v (len.symm ▸ pos)

/-- Build a pullback from the forward table. Swapping the images `i` and `f i`
    fixes `i` without disturbing any fixed index outside the remaining list. -/
private theorem inverse_on (hn : 2 ≤ n) (xs : List (Fin n)) {f : Fin n → Fin n}
    (hf : Function.Injective f) (fix : ∀ k, k ∉ xs → f k = k) :
    ∃ p, (∀ k, p (f k) = k) ∧ Kraus (concrete hn) (pull p) := by
  induction xs generalizing f with
  | nil => exact ⟨id, fun k => fix k (by simp), .ident⟩
  | cons i xs ih =>
    let t := transposition i (f i)
    have ht : Function.Injective t := by intro a b; unfold t transposition; grind
    have tail : ∀ k, k ∉ xs → t (f k) = k := by
      intro k hk
      by_cases e : k = i
      · subst k; exact ite_eq_left rfl
      have h := fix k (by simp [e, hk])
      have ne : k ≠ f i := fun he => e (hf (h.trans he))
      simp only [t, transposition, h, ite_eq_right ne, ite_eq_right e]
    obtain ⟨p, hp, hK⟩ := ih (f := fun k => t (f k)) (fun _ _ h => hf (ht h)) tail
    have composed := (kraus_transposition hn i (f i)).comp hK
    exact ⟨fun k => p (t k), hp, composed⟩

theorem kraus_relabel (hn : 2 ≤ n) {f : Fin n → Fin n} (hf : AtomPermutation f) :
    Kraus (concrete hn) (relabel f) := by
  obtain ⟨p, hp, hK⟩ := inverse_on hn (List.finRange n) hf.1
    (fun k hk => False.elim (hk (List.mem_finRange k)))
  have he : relabel f = pull p := by
    funext A
    refine Mat.ext rfl ?_; intro j
    obtain ⟨k, rfl⟩ := hf.2 j
    simp only [relabel, pull, Four.push_apply hf.1, hp]
  rw [he]; exact hK

#print axioms kraus_reflect
#print axioms kraus_relabel

end CCV.Congruence
