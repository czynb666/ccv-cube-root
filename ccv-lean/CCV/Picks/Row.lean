import CCV.Picks.Base
import CCV.Model.Named

namespace CCV.Picks

open CCV.Model

variable {m : Nat} {v : Fin (m + m) → Bool} {t g : Fin m}
  {r : Ranking m} {taken : Fin m → Prop}

private theorem run_cons (a : Fin m) (xs : List (Fin m)) :
    Named.run v (row t (a :: xs)) =
      Named.run (Named.step v (left t, right a)) (row t xs) := rfl

private theorem step_fixed {a : Fin m} (h : v (left t) = false ∨ v (right a) = true) :
    Named.step v (left t, right a) = v := by
  funext i
  by_cases l : i = left t
  · rcases h with h | h <;> simp [Named.step, l, h]
  by_cases b : i = right a
  · rcases h with h | h <;> simp [Named.step, b, h]
  simp [Named.step, l, b]

private theorem run_spent (hl : v (left t) = false) (xs : List (Fin m)) :
    Named.run v (row t xs) = v := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [run_cons, step_fixed (.inl hl), ih]

private theorem prefix_aux {xs ys pre post : List (Fin m)}
    (hf : v (right g) = false) (hp : ∀ b ∈ xs, v (right b) = true)
    (hs : xs ++ g :: ys = pre ++ post) :
    Named.run v (row t pre) = if g ∈ pre then Named.step v (left t, right g) else v := by
  induction pre generalizing xs with
  | nil => simp [row, Named.run]
  | cons a pre ih =>
    rw [run_cons]
    cases xs with
    | nil =>
      have e : g = a := (List.cons.inj hs).1
      subst a
      rw [run_spent (by simp [Named.step, hf])]
      simp
    | cons b xs =>
      obtain ⟨rfl, tail⟩ := List.cons.inj hs
      have hb := hp b (by simp)
      have ne : g ≠ b := by
        intro h
        subst b
        simp [hf] at hb
      rw [step_fixed (.inr hb), ih (fun c hc => hp c (by simp [hc])) tail]
      simp [ne]

private theorem right_free (hr : ∀ a, v (right a) = true ↔ taken a) (free : ¬ taken g) :
    v (right g) = false := by
  simpa using (mt (hr g).mp free)

/-- At every cut, the state is the input or just the result of the chosen comparison. -/
theorem row_prefix_eq (t : Fin m) (hr : ∀ a, v (right a) = true ↔ taken a)
    (hfirst : First r taken g) {pre post : List (Fin m)} (hs : r.goods = pre ++ post) :
    Named.run v (row t pre) = if g ∈ pre then Named.step v (left t, right g) else v := by
  obtain ⟨free, xs, ys, split, hp⟩ := hfirst
  exact prefix_aux (right_free hr free) (fun b hb => (hr b).mpr (hp b hb))
    (split.symm.trans hs)

theorem row_run_eq_step (t : Fin m) (hr : ∀ a, v (right a) = true ↔ taken a)
    (hfirst : First r taken g) :
    Named.run v (row t r.goods) = Named.step v (left t, right g) := by
  rw [row_prefix_eq t hr hfirst (List.append_nil r.goods).symm, ite_eq_left (r.all g)]

theorem row_state (hl : v (left t) = true)
    (hr : ∀ a, v (right a) = true ↔ taken a) (hfirst : First r taken g) :
    Named.run v (row t r.goods) (left t) = false ∧
    (∀ s, s ≠ t → Named.run v (row t r.goods) (left s) = v (left s)) ∧
    (∀ a, Named.run v (row t r.goods) (right a) = true ↔ taken a ∨ a = g) := by
  have hf := right_free hr hfirst.1
  rw [row_run_eq_step t hr hfirst]
  refine ⟨by simp [Named.step, hf], ?_, ?_⟩
  · intro s ne
    simp [Named.step, ne]
  · intro a
    by_cases e : a = g <;> simp [Named.step, hl, e, hr]

variable {pre post : List (Fin m)} {a : Fin m}

/-- A different good leaves membership of `g` in the scanned prefix unchanged. -/
theorem row_skip (t : Fin m) (hr : ∀ a, v (right a) = true ↔ taken a)
    (hfirst : First r taken g) (hs : r.goods = pre ++ a :: post) (ne : a ≠ g) :
    Named.step (Named.run v (row t pre)) (left t, right a) = Named.run v (row t pre) := by
  have before := row_prefix_eq t hr hfirst hs
  have after := row_prefix_eq t hr hfirst (pre := pre ++ [a]) (post := post)
    (by simpa using hs)
  rw [row, List.map_append, List.map_singleton, Named.run_snoc] at after
  exact after.trans (by simpa [Ne.symm ne] using before.symm)

theorem row_hit_iff (hl : v (left t) = true)
    (hr : ∀ a, v (right a) = true ↔ taken a) (hfirst : First r taken g)
    (hs : r.goods = pre ++ a :: post) :
    (Named.run v (row t pre) (left t) = true ∧
      Named.run v (row t pre) (right a) = false) ↔ a = g := by
  constructor
  · rintro ⟨hleft, hright⟩
    by_cases e : a = g
    · exact e
    have eq := congrFun (row_skip t hr hfirst hs e) (left t)
    simp [Named.step, hleft, hright] at eq
  · rintro rfl
    have nd := r.nodup
    rw [hs, List.nodup_append] at nd
    have fresh : a ∉ pre := fun ha => nd.2.2 a ha a (by simp) rfl
    rw [row_prefix_eq t hr hfirst hs, ite_eq_right fresh]
    exact ⟨hl, right_free hr hfirst.1⟩

theorem row_change_iff (hl : v (left t) = true)
    (hr : ∀ a, v (right a) = true ↔ taken a) (hfirst : First r taken g)
    (hs : r.goods = pre ++ a :: post) :
    let w := Named.run v (row t pre)
    let w' := Named.step w (left t, right a)
    (w (left t) = true ∧ w (right a) = false ∧
      w' (left t) = false ∧ w' (right a) = true) ↔ a = g := by
  constructor
  · exact fun h => (row_hit_iff hl hr hfirst hs).mp ⟨h.1, h.2.1⟩
  · intro e
    obtain ⟨l, b⟩ := (row_hit_iff hl hr hfirst hs).mpr e
    exact ⟨l, b, by simp [Named.step, l, b], by simp [Named.step, l]⟩

/-- The two prefix times are relative to the start of the row. -/
theorem row_change_at_iff (hl : v (left t) = true)
    (hr : ∀ a, v (right a) = true ↔ taken a) (hfirst : First r taken g)
    {i : Nat} (hi : i < r.goods.length) :
    let a := r.goods[i]
    let w := Named.run v ((row t r.goods).take i)
    let w' := Named.run v ((row t r.goods).take (i + 1))
    (w (left t) = true ∧ w (right a) = false ∧
      w' (left t) = false ∧ w' (right a) = true) ↔ a = g := by
  have hs : r.goods = r.goods.take i ++ r.goods[i] :: r.goods.drop (i + 1) := by
    rw [List.getElem_cons_drop hi, List.take_append_drop]
  simpa only [row, ← List.map_take, List.take_succ_eq_append_getElem hi,
    List.map_append, List.map_singleton, Named.run_snoc] using row_change_iff hl hr hfirst hs

#print axioms row_prefix_eq
#print axioms row_run_eq_step
#print axioms row_state
#print axioms row_skip
#print axioms row_hit_iff
#print axioms row_change_iff
#print axioms row_change_at_iff

end CCV.Picks
