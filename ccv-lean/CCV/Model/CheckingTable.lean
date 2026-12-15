import Init

namespace CCV.Model

variable {N : Nat}

/-- Mathematical permutation test on a total atom table, with unique preimages. -/
def AtomPermutation (f : Fin N → Fin N) : Prop :=
  Function.Injective f ∧ (∀ j, ∃ i, f i = j)

private theorem injOn_of_nodup_map {α β : Type} (f : α → β) (xs : List α)
    (h : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs)
    (he : f a = f b) : a = b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with ax | as' <;> rcases List.mem_cons.mp hb with bx | bs'
    · exact ax.trans bx.symm
    · exact False.elim (fresh (List.mem_map.mpr ⟨_, bs', he.symm.trans (congrArg f ax)⟩))
    · exact False.elim (fresh (List.mem_map.mpr ⟨_, as', he.trans (congrArg f bx)⟩))
    · exact ih tail as' bs'

theorem atomTable_nodup_iff_injective (f : Fin N → Fin N) :
    ((List.finRange N).map f).Nodup ↔ Function.Injective f := by
  constructor
  · intro h a b
    exact injOn_of_nodup_map f _ h (List.mem_finRange a) (List.mem_finRange b)
  · intro inj
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun ne he => ne (inj he)) (List.nodup_finRange N)

theorem atomTable_nodup_iff (f : Fin N → Fin N) :
    ((List.finRange N).map f).Nodup ↔ AtomPermutation f := by
  constructor
  · intro h
    refine ⟨(atomTable_nodup_iff_injective f).mp h, fun j => ?_⟩
    by_cases hj : j ∈ (List.finRange N).map f
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp hj
      exact ⟨i, hi⟩
    · -- A missing value would give N+1 distinct elements in Fin N.
      have nd := List.nodup_cons.mpr ⟨hj, h⟩
      have sub : j :: (List.finRange N).map f ⊆ List.finRange N := fun {_} _ => List.mem_finRange _
      have := nd.length_le_of_subset sub
      simp at this
      exact False.elim (Nat.not_succ_le_self N this)
  · exact fun h => (atomTable_nodup_iff_injective f).mpr h.1

/-- Check all pairs of labels, without enumerating permutations. -/
instance (f : Fin N → Fin N) : Decidable (AtomPermutation f) :=
  decidable_of_iff (∀ a b, f a = f b → a = b)
    ((atomTable_nodup_iff_injective f).symm.trans (atomTable_nodup_iff f))

#print axioms atomTable_nodup_iff

end CCV.Model
