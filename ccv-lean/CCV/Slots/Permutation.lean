import CCV.Slots.Kraus

namespace CCV.Slots

open CCV.Ball CCV.Spin CCV.Model

variable {n : Nat}

def exchange (i j k : Fin n) := if k = i then j else if k = j then i else k

theorem exchange_inv (i j k : Fin n) : exchange i j (exchange i j k) = k := by
  unfold exchange; grind

theorem exchange_perm (i j : Fin n) : AtomPermutation (exchange i j) := by
  constructor
  · intro a b h
    exact (exchange_inv i j a).symm.trans ((congrArg (exchange i j) h).trans (exchange_inv i j b))
  · exact fun k => ⟨_, exchange_inv i j k⟩

private def normalDiff (i j : Fin n) : Mat n := ⟨0, fun k => normal i k - normal j k⟩

private theorem normalDiff_dot (i j : Fin n) (z : Z n) :
    dot (normalDiff i j).z z = d n * (z i - z j) := by
  rw [normalDiff, dot_sub_left, dot_normal, dot_normal]; grind

/-- A coordinate transposition is the negative of a Clifford reflection
    on the vector part. Its rational weight normalizes the square of S. -/
theorem exchange_compress (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) (A : Mat n) :
    relabel (exchange i j) A =
      scl (2*d n)⁻¹ (hat (compress (sub (G i) (G j)) A)) := by
  let S := normalDiff i j
  have hi : S.z i = 1 := by
    simp only [S, normalDiff, normal, Four.spike, ite_eq_right hij]; grind
  have hj : S.z j = -1 := by
    simp only [S, normalDiff, normal, Four.spike, ite_eq_right (Ne.symm hij)]; grind
  have hz : S.a = 0 := rfl
  have hd : det S = -(2*d n) := by
    rw [det, normalDiff_dot, hi, hj, hz]; grind
  have hp := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.mul_pos (show (0 : Rat) < 2 by decide) (d_pos hn)))
  have he : sub (G i) (G j) = S := Mat.ext Rat.sub_self (fun _ => rfl)
  rw [he, compress_eq, hd, normalDiff_dot, hz]
  apply Mat.ext
  · simp only [relabel, scl, hat, sub, hz]; grind
  · intro k
    have ep : (relabel (exchange i j) A).z k = A.z (exchange i j k) := by
      have t := Four.push_apply (exchange_perm i j).1 A.z (exchange i j k)
      rw [exchange_inv] at t; exact t
    rw [ep]
    by_cases hki : k = i
    · subst k; simp only [exchange, scl, hat, sub, Four.scale, hi]; grind
    by_cases hkj : k = j
    · subst k; simp only [exchange, ite_eq_right hki, scl, hat, sub, Four.scale, hj]; grind
    have hk : S.z k = 0 := by
      simp only [S, normalDiff, normal, Four.spike, ite_eq_right hki, ite_eq_right hkj, Rat.sub_self]
    simp only [exchange, ite_eq_right hki, ite_eq_right hkj, scl, hat, sub, Four.scale, hk]; grind

private theorem relabel_comp {p f : Fin n → Fin n} (hp : AtomPermutation p) (hf : AtomPermutation f)
    (A : Mat n) : relabel p (relabel f A) = relabel (fun i => p (f i)) A := by
  refine Mat.ext rfl ?_; intro k
  obtain ⟨j, rfl⟩ := hp.2 k
  obtain ⟨i, rfl⟩ := hf.2 j
  have hi : Function.Injective (fun a => p (f a)) := fun _ _ h => hf.1 (hp.1 h)
  change Four.push p (Four.push f A.z) (p (f i)) = Four.push (fun a => p (f a)) A.z (p (f i))
  rw [Four.push_apply hp.1, Four.push_apply hf.1, Four.push_apply hi A.z i]

private theorem relabel_kraus_on (hn : 2 ≤ n) (xs : List (Fin n)) (f : Fin n → Fin n)
    (hf : AtomPermutation f) (hx : ∀ k, k ∉ xs → f k = k) :
    Kraus (concrete hn) (fun A _ => relabel f A) := by
  induction xs generalizing f with
  | nil =>
    apply (Kraus.left (concrete hn)).congr
    intro A _; refine Mat.ext rfl ?_; intro k
    have t := Four.push_apply hf.1 A.z k
    rw [hx k (by simp)] at t; exact t.symm
  | cons i xs ih =>
    by_cases h : i = f i
    · apply ih f hf
      intro k hk; by_cases e : k = i
      · subst k; exact h.symm
      exact hx k (by simp [hk,e])
    let p := exchange i (f i)
    have hp : AtomPermutation p := exchange_perm ..
    let g := fun k => p (f k)
    have hg : AtomPermutation g := by
      refine ⟨fun _ _ he => hf.1 (hp.1 he), ?_⟩
      intro k
      obtain ⟨j, rfl⟩ := hp.2 k
      obtain ⟨a, rfl⟩ := hf.2 j
      exact ⟨a,rfl⟩
    have subproblem := ih g hg (by
      intro k hk; by_cases e : k = i
      · subst k; simp only [g, p, exchange, ite_eq_right (Ne.symm h), ↓reduceIte]
      have hfix := hx k (by simp [hk,e])
      have hne : k ≠ f i := fun eq => e (hf.1 (hfix.trans eq))
      simp only [g, p, hfix, exchange, ite_eq_right e, ite_eq_right hne])
    have hr := Rat.inv_pos.mpr (Rat.mul_pos (show (0 : Rat) < 2 by decide) (d_pos hn))
    apply ((subproblem.sandwich (sub (G i) (G (f i)))).grade.scale (Rat.le_of_lt hr)).congr
    intro A _
    rw [← exchange_compress hn h, relabel_comp hp hg]
    exact congrArg (fun b => relabel b A) (funext fun k => exchange_inv i (f i) (f k))

theorem Kraus.relabel (hn : 2 ≤ n) {f : Fin n → Fin n} (hf : AtomPermutation f) :
    Kraus (concrete hn) (fun A _ => Spin.relabel f A) :=
  relabel_kraus_on hn (List.finRange n) f hf (fun k hk => False.elim (hk (List.mem_finRange k)))

#print axioms exchange_compress
#print axioms Kraus.relabel

end CCV.Slots
