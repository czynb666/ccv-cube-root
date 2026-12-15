import CCV.Encoding.MixedCheck

namespace CCV.Encoding.Extra.Mixed

open Model Words

variable {m n N : Nat} {ds : Rows n N} {b : Data m n N}

def LinearRows (ds : Rows n N) : Prop :=
  ∀ i, ((ds i).refs.Nodup ∧ ∀ p ∈ (ds i).refs, p < 2*i.val) ∧
    ∀ j : Fin n, j.val < i.val → ∀ p ∈ (ds i).refs, p ∉ (ds j).refs

/-- Residual slot test: presence and kind, including type propagation through copies. -/
def SlotKinds (ds : Rows n N) : Prop :=
  ∀ i, (ds i).inputsOK (kindsOf ((List.ofFn ds).take i.val)).out

private theorem prefix_state (gs : List (Gate N)) :
    (kindsOf gs).time = gs.length ∧ (kindsOf gs).used = gs.flatMap Gate.refs := by
  suffices ∀ a : Store Kind, (gs.foldl extendKinds a).time = a.time + gs.length ∧
      (gs.foldl extendKinds a).used = a.used ++ gs.flatMap Gate.refs by
    simpa [kindsOf, Store.empty] using this Store.empty
  induction gs with
  | nil => simp
  | cons g gs ih =>
    intro a
    rw [List.foldl_cons, (ih _).1, (ih _).2]
    simp [extendKinds, Nat.add_assoc, Nat.add_comm 1]

private theorem prior_iff (ds : Rows n N) (i : Fin n) (p : Nat) :
    p ∈ (kindsOf ((List.ofFn ds).take i.val)).used ↔
    ∃ j : Fin n, j.val < i.val ∧ p ∈ (ds j).refs := by
  rw [(prefix_state _).2, List.mem_flatMap]
  constructor
  · rintro ⟨g, hg, hp⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have hj' : j < i.val := by simp at hj; omega
    rw [List.getElem_take, List.getElem_ofFn] at hp
    exact ⟨⟨j, Nat.lt_trans hj' i.isLt⟩, hj', hp⟩
  · rintro ⟨j, hj, hp⟩
    refine ⟨ds j, List.mem_iff_getElem.mpr ⟨j.val, by simp [hj], ?_⟩, hp⟩
    rw [List.getElem_take, List.getElem_ofFn]

private theorem step_take (ds : Rows n N) (i : Fin n) :
    (List.ofFn ds).take (i.val + 1) = (List.ofFn ds).take i.val ++ [ds i] := by
  simp [List.take_add_one]

private theorem at_valid (ht : WellTyped (List.ofFn ds)) (i : Fin n) :
    ValidAt (kindsOf ((List.ofFn ds).take i.val)) (ds i) := by
  have h := List.take_append_drop (i.val+1) (List.ofFn ds)
  rw [step_take, List.append_assoc, List.singleton_append] at h
  exact ht _ _ _ h.symm

private theorem prefix_linear (hl : LinearRows ds) (k : Nat) (hk : k ≤ n) :
    (((List.ofFn ds).take k).flatMap Gate.refs).Nodup := by
  induction k with
  | zero => simp
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    rw [step_take ds i, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
    refine ⟨ih (by omega), (hl i).1.1, ?_⟩
    intro p hp q hq heq
    subst q
    rw [← (prefix_state _).2, prior_iff ds i] at hp
    obtain ⟨j, hj, he⟩ := hp
    exact (hl i).2 j hj p hq he

theorem wellTyped_rows (ds : Rows n N) : WellTyped (List.ofFn ds) ↔
    (∀ i, (ds i).paramsOK) ∧ LinearRows ds ∧ SlotKinds ds := by
  have tm (i : Fin n) : (kindsOf ((List.ofFn ds).take i.val)).time = i.val := by
    rw [(prefix_state _).1, List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_of_lt i.isLt)]
  constructor
  · intro ht
    refine ⟨fun i => (at_valid ht i).2.2.2.1, ?_, fun i => (at_valid ht i).2.2.2.2⟩
    intro i
    obtain ⟨_, hn, hp, _⟩ := at_valid ht i
    rw [tm] at hp
    exact ⟨⟨hn, fun p h => (hp p h).2⟩, fun j hj p h he =>
      (hp p h).1 ((prior_iff ds i p).mpr ⟨j, hj, he⟩)⟩
  · rintro ⟨ha, hl, ht⟩
    have hv (i : Fin n) : ValidAt (kindsOf ((List.ofFn ds).take i.val)) (ds i) := by
      refine ⟨?_, (hl i).1.1, ?_, ha i, ht i⟩
      · rw [(prefix_state _).2]
        exact prefix_linear hl _ (Nat.le_of_lt i.isLt)
      · intro p hp
        rw [tm, prior_iff]
        refine ⟨?_, (hl i).1.2 p hp⟩
        rintro ⟨j, hj, he⟩
        exact (hl i).2 j hj p hp he
    intro pre g post eq
    have hlen := congrArg List.length eq
    simp only [List.length_ofFn, List.length_append, List.length_cons] at hlen
    let i : Fin n := ⟨pre.length, by omega⟩
    have hg : (List.ofFn ds)[i.val]? = some (ds i) := by simp
    rw [eq, List.getElem?_append_right (Nat.le_refl _)] at hg
    have he : g = ds i := by simpa [i] using hg
    have h := hv i
    rw [eq, ← he] at h
    simpa [i, kindsOf] using h

def lineRow (m n N i : Nat) : Expr :=
  header m n N i fun r =>
    .and (.lit (decide ((portList r).Nodup ∧ ∀ p ∈ portList r, p < 2*i)))
      (allFin n fun j => if j.val < i then header m n N j.val fun t =>
        .lit (decide (∀ p ∈ portList r, p ∉ portList t)) else .lit true)

def shapeTest (m n N : Nat) : Expr :=
  .and (syntaxTest m n N) (allFin n fun i => lineRow m n N i.val)

theorem Reads.eval_lineRow (h : Reads b ds) (i : Fin n) :
    (lineRow m n N i.val).eval b.env = true ↔
      ((ds i).refs.Nodup ∧ ∀ p ∈ (ds i).refs, p < 2*i.val) ∧
      ∀ j : Fin n, j.val < i.val → ∀ p ∈ (ds i).refs, p ∉ (ds j).refs := by
  rw [lineRow, eval_header b i, (h i).1, portList_code, Expr.eval, Bool.and_eq_true,
    Expr.eval, decide_eq_true_eq, eval_allFin]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  by_cases hj : j.val < i.val
  · rw [ite_eq_left hj, eval_header b j, (h j).1, portList_code, Expr.eval, decide_eq_true_eq]
    simp [hj]
  · simp [hj, Expr.eval]

theorem eval_shapeTest (b : Data m n N) :
    (shapeTest m n N).eval b.env = true ↔
      3 ≤ N ∧ ∃ ds, Reads b ds ∧ (∀ i, (ds i).paramsOK) ∧ LinearRows ds := by
  rw [shapeTest, Expr.eval, Bool.and_eq_true, eval_syntaxTest, eval_allFin]
  constructor
  · rintro ⟨⟨hn, ds, h, hp⟩, hl⟩
    exact ⟨hn, ds, h, hp, fun i => (h.eval_lineRow i).mp (hl i)⟩
  · rintro ⟨hn, ds, h, hp, hl⟩
    exact ⟨⟨hn, ds, h, hp⟩, fun i => (h.eval_lineRow i).mpr (hl i)⟩

theorem decode_iff_shape : decode b = some ds ↔
    (shapeTest m n N).eval b.env = true ∧ Reads b ds ∧ SlotKinds ds := by
  rw [eval_shapeTest, decode_iff, wellTyped_rows]
  constructor
  · rintro ⟨hr, hn, hp, hl, ht⟩
    exact ⟨⟨hn, ds, hr, hp, hl⟩, hr, ht⟩
  · rintro ⟨⟨hn, es, he, hp, hl⟩, hr, ht⟩
    obtain rfl := he.unique hr
    exact ⟨hr, hn, hp, hl, ht⟩

theorem execute_iff_shape (b : Data m n N) : (∃ a, execute b = some a) ↔
    (shapeTest m n N).eval b.env = true ∧ ∃ ds, Reads b ds ∧ SlotKinds ds := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨ds, hd, _⟩ := Option.bind_eq_some_iff.mp ha
    exact ⟨(decode_iff_shape.mp hd).1, ds, (decode_iff_shape.mp hd).2⟩
  · rintro ⟨hs, ds, hr, ht⟩
    have hd := decode_iff_shape.mpr ⟨hs, hr, ht⟩
    obtain ⟨a, ha⟩ := (wellTyped_iff_run b.input _).mp (decode_iff.mp hd).2.2
    exact ⟨a, by rw [execute, hd, Option.bind_some, ha]⟩

#print axioms wellTyped_rows
#print axioms eval_shapeTest
#print axioms execute_iff_shape

end CCV.Encoding.Extra.Mixed
