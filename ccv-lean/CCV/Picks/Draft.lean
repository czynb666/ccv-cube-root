import CCV.Picks.Base

namespace CCV.Picks

variable {m : Nat} {r : Fin m → Ranking m} {pick other : Fin m → Fin m}

/-- Even if earlier turns had repeated a good, fewer than m entries cannot cover the row. -/
private theorem available (s : Ranking m) (used : List (Fin m)) (ht : used.length < m) :
    (s.goods.find? fun g => decide (g ∉ used)).isSome := by
  cases he : s.goods.find? (fun g => decide (g ∉ used)) with
  | some g => rfl
  | none =>
    have sub : s.goods ⊆ used := by
      intro g hg
      simpa using List.find?_eq_none.mp he g hg
    have hle := s.nodup.length_le_of_subset sub
    rw [s.length] at hle
    exact False.elim (Nat.not_le_of_gt ht hle)

private def earlier (t : Fin m) (u : Fin t.val) : Fin m :=
  ⟨u.val, Nat.lt_trans u.isLt t.isLt⟩

private def step (s : Ranking m) (t : Fin m) (past : Fin t.val → Fin m) : Fin m :=
  (s.goods.find? fun g => decide (g ∉ List.ofFn past)).get
    (available s _ (by simp))

private theorem first_iff_step (s : Ranking m) (pick : Fin m → Fin m) (t g : Fin m) :
    First s (Taken pick t) g ↔ step s t (fun u => pick (earlier t u)) = g := by
  have mem (a : Fin m) : a ∈ List.ofFn (fun u => pick (earlier t u)) ↔ Taken pick t a := by
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨u, he⟩
      exact ⟨earlier t u, u.isLt, he⟩
    · rintro ⟨u, hu, he⟩
      exact ⟨⟨u.val, hu⟩, he⟩
  rw [step, ← Option.some_inj, Option.some_get, List.find?_eq_some_iff_append]
  simp [First, mem]

/-- A turn only consults the choices at the strictly smaller indices. -/
def draft (r : Fin m → Ranking m) (t : Fin m) : Fin m :=
  step (r t) t (fun u => draft r (earlier t u))
termination_by t.val
decreasing_by exact u.isLt

theorem draft_spec (r : Fin m → Ranking m) : Draft r (draft r) := by
  intro t
  rw [first_iff_step, draft]

theorem draft_exists (r : Fin m → Ranking m) : ∃ pick, Draft r pick :=
  ⟨draft r, draft_spec r⟩

theorem Draft.unique (h : Draft r pick) (ho : Draft r other) : pick = other := by
  funext t
  obtain ⟨k, hk⟩ := t
  induction k using Nat.strongRecOn with
  | ind k ih =>
    let t : Fin m := ⟨k, hk⟩
    have eq : (fun u => pick (earlier t u)) = (fun u => other (earlier t u)) :=
      funext fun u => ih u.val u.isLt (earlier t u).isLt
    have hp := (first_iff_step _ _ _ _).mp (h t)
    have hq := (first_iff_step _ _ _ _).mp (ho t)
    exact hp.symm.trans ((congrArg (step (r t) t) eq).trans hq)

theorem Draft.injective (h : Draft r pick) : Function.Injective pick := by
  intro t u he
  apply Decidable.byContradiction
  intro hne
  rcases Fin.lt_or_lt_of_ne hne with htu | hut
  · exact (h u).1 ⟨t, htu, he⟩
  · exact (h t).1 ⟨u, hut, he.symm⟩

theorem Draft.surjective (h : Draft r pick) : ∀ g, ∃ t, pick t = g := by
  intro g
  by_cases hg : g ∈ (List.finRange m).map pick
  · obtain ⟨t, _, he⟩ := List.mem_map.mp hg
    exact ⟨t, he⟩
  · -- A missing good would extend the list to m + 1 distinct goods.
    have nd : ((List.finRange m).map pick).Nodup :=
      List.pairwise_map.mpr (List.Pairwise.imp (fun ne he => ne (h.injective he))
        (List.nodup_finRange m))
    have sub : g :: (List.finRange m).map pick ⊆ List.finRange m := fun {_} _ => List.mem_finRange _
    have hle := (List.nodup_cons.mpr ⟨hg, nd⟩).length_le_of_subset sub
    simp only [List.length_cons, List.length_map, List.length_finRange] at hle
    exact False.elim (Nat.not_succ_le_self m hle)

theorem Draft.bijective (h : Draft r pick) : Function.Injective pick ∧ ∀ g, ∃ t, pick t = g :=
  ⟨h.injective, h.surjective⟩

/-- The selected good is weakly preferred to every available good, even with ties. -/
theorem First.best {s : Ranking m} {taken : Fin m → Prop} {g : Fin m}
    (h : First s taken g) (w : Fin m → Nat)
    (hw : s.goods.Pairwise (fun a b => w b ≤ w a)) (a : Fin m) (ha : ¬ taken a) :
    w a ≤ w g := by
  obtain ⟨_, pre, post, he, ht⟩ := h
  have hm := s.all a
  rw [he] at hm hw
  rcases List.mem_append.mp hm with hp | hp
  · exact False.elim (ha (ht a hp))
  rcases List.mem_cons.mp hp with rfl | hpost
  · exact Nat.le_refl _
  · exact (List.pairwise_cons.mp (List.pairwise_append.mp hw).2.1).1 a hpost

theorem Draft.dominates (h : Draft r pick) (v : Fin m → Fin m → Nat)
    (hv : ∀ t, (r t).goods.Pairwise (fun a b => v t b ≤ v t a)) :
    ∀ t u : Fin m, t < u → v t (pick u) ≤ v t (pick t) := by
  intro t u htu
  apply (h t).best (v t) (hv t)
  rintro ⟨s, hst, he⟩
  exact (h u).1 ⟨s, Fin.lt_trans hst htu, he⟩

#print axioms draft_spec
#print axioms draft_exists
#print axioms Draft.unique
#print axioms Draft.injective
#print axioms Draft.surjective
#print axioms Draft.bijective
#print axioms First.best
#print axioms Draft.dominates

end CCV.Picks
