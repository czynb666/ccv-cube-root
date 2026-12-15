import CCV.Model.Machine

namespace CCV.Encoding

open Model

/-- Occupied slots of row `j`; a reserved but empty slot is not a port. -/
def Produces (j : Nat) (g : BGate) (p : Nat) : Prop :=
  match g with
  | .pad | .drop _ => False
  | .input _ | .const _ | .copy _ | .neg _ => p = 2 * j
  | .cmp _ _ => p = 2 * j ∨ p = 2 * j + 1

/-- Row checks and pairwise consumption checks on the syntax alone. -/
def Legal (gs : List BGate) : Prop :=
  (∀ (i : Nat) (g : BGate), gs[i]? = some g → g.refs.Nodup ∧
    ∀ p ∈ g.refs, ∃ j h, gs[j]? = some h ∧ j < i ∧ Produces j h p) ∧
  (∀ (i k : Nat) (g h : BGate), gs[i]? = some g → gs[k]? = some h → i < k →
    ∀ p ∈ g.refs, p ∉ h.refs)

theorem Produces.bounds {j g p} (h : Produces j g p) : 2 * j ≤ p ∧ p < 2 * (j + 1) := by
  cases g <;> simp [Produces] at h
  all_goals first | subst p | rcases h with rfl | rfl
  all_goals simp [Nat.mul_succ]

variable {gs : List BGate} {g h : BGate} {i p : Nat}

theorem Legal.ref_lt (legal : Legal gs) (hi : gs[i]? = some g) (hp : p ∈ g.refs) :
    p < 2 * i := by
  obtain ⟨j, _, _, hji, prod⟩ := (legal.1 _ _ hi).2 p hp
  exact Nat.lt_of_lt_of_le prod.bounds.2 (Nat.mul_le_mul_left 2 hji)

private theorem index_lt_length (hi : gs[i]? = some g) : i < gs.length := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hi
  exact lt

private theorem row_snoc : (gs ++ [g])[i]? = some h ↔
    gs[i]? = some h ∨ i = gs.length ∧ h = g := by
  by_cases hi : i < gs.length
  · simp [List.getElem?_append_left hi, Nat.ne_of_lt hi]
  rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]
  by_cases he : i = gs.length
  · simp [he, eq_comm]
  · rw [List.getElem?_eq_none (show (gs ++ [g]).length ≤ i by simp; omega)]
    simp [he]

private theorem consumed_iff : p ∈ gs.flatMap BGate.refs ↔
    ∃ (i : Nat) (g : BGate), gs[i]? = some g ∧ p ∈ g.refs := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨g, hg, hp⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hg
    exact ⟨i, g, hi, hp⟩
  · rintro ⟨i, g, hi, hp⟩
    exact ⟨g, List.mem_iff_getElem?.mpr ⟨i, hi⟩, hp⟩

/-- An archived port need not still be available for consumption. -/
def HasPort (gs : List BGate) (p : Nat) : Prop :=
  ∃ j h, gs[j]? = some h ∧ Produces j h p

theorem HasPort.lt (hp : HasPort gs p) : p < 2 * gs.length := by
  obtain ⟨j, h, hj, prod⟩ := hp
  exact Nat.lt_of_lt_of_le prod.bounds.2 (Nat.mul_le_mul_left 2 (index_lt_length hj))

theorem hasPort_snoc : HasPort (gs ++ [g]) p ↔ HasPort gs p ∨ Produces gs.length g p := by
  constructor
  · rintro ⟨j, h, hj, prod⟩
    rcases row_snoc.mp hj with hj | ⟨rfl, rfl⟩
    · exact .inl ⟨j, h, hj, prod⟩
    · exact .inr prod
  · rintro (⟨j, h, hj, prod⟩ | prod)
    · exact ⟨j, h, row_snoc.mpr (.inl hj), prod⟩
    · exact ⟨_, _, row_snoc.mpr (.inr ⟨rfl, rfl⟩), prod⟩

theorem legal_snoc : Legal (gs ++ [g]) ↔ Legal gs ∧ g.refs.Nodup ∧
    ∀ p ∈ g.refs, HasPort gs p ∧ p ∉ gs.flatMap BGate.refs := by
  have last : (gs ++ [g])[gs.length]? = some g := row_snoc.mpr (.inr ⟨rfl, rfl⟩)
  constructor
  · rintro ⟨rows, pairs⟩
    obtain ⟨nd, reads⟩ := rows _ _ last
    refine ⟨⟨?_, ?_⟩, nd, ?_⟩
    · intro i a hi
      obtain ⟨ha, ra⟩ := rows i a (row_snoc.mpr (.inl hi))
      refine ⟨ha, fun p hp => ?_⟩
      obtain ⟨j, b, hj, hji, prod⟩ := ra p hp
      rw [List.getElem?_append_left (Nat.lt_trans hji (index_lt_length hi))] at hj
      exact ⟨j, b, hj, hji, prod⟩
    · intro i k a b hi hk
      exact pairs i k a b (row_snoc.mpr (.inl hi)) (row_snoc.mpr (.inl hk))
    · intro p hp
      obtain ⟨j, b, hj, hjl, prod⟩ := reads p hp
      rw [List.getElem?_append_left hjl] at hj
      refine ⟨⟨j, b, hj, prod⟩, fun used => ?_⟩
      obtain ⟨i, a, hi, ha⟩ := consumed_iff.mp used
      exact pairs i _ a g (row_snoc.mpr (.inl hi)) last (index_lt_length hi) p ha hp
  · rintro ⟨⟨rows, pairs⟩, nd, reads⟩
    constructor
    · intro i a hi
      rcases row_snoc.mp hi with hi | ⟨rfl, rfl⟩
      · obtain ⟨ha, ra⟩ := rows i a hi
        refine ⟨ha, fun p hp => ?_⟩
        obtain ⟨j, b, hj, hji, prod⟩ := ra p hp
        exact ⟨j, b, row_snoc.mpr (.inl hj), hji, prod⟩
      · refine ⟨nd, fun p hp => ?_⟩
        obtain ⟨j, b, hj, prod⟩ := (reads p hp).1
        exact ⟨j, b, row_snoc.mpr (.inl hj), index_lt_length hj, prod⟩
    · intro i k a b hi hk hik
      have hkl := index_lt_length hk
      simp only [List.length_append, List.length_singleton] at hkl
      rw [List.getElem?_append_left (show i < gs.length by omega)] at hi
      rcases row_snoc.mp hk with hk | ⟨rfl, rfl⟩
      · exact pairs i k a b hi hk hik
      · exact fun p ha hp => (reads p hp).2 (consumed_iff.mpr ⟨i, a, hi, ha⟩)

private def Occupied (z : Option Bool × Option Bool) (j p : Nat) : Prop :=
  (p = 2 * j ∧ ∃ b, z.1 = some b) ∨ (p = 2 * j + 1 ∧ ∃ b, z.2 = some b)

private theorem eval_spec (x : Nat → Bool) (v : Nat → Option Bool) (g : BGate) :
    ((∃ z, g.eval x v = some z) ↔ ∀ p ∈ g.refs, ∃ b, v p = some b) ∧
    ∀ z, g.eval x v = some z → ∀ j p, Occupied z j p ↔ Produces j g p := by
  cases g with
  | cmp a b =>
    cases ha : v a <;> cases hb : v b <;>
      simp [BGate.eval, BGate.refs, ha, hb, Occupied, Produces]
    rename_i u w
    cases u <;> cases w <;> simp
  | drop a | copy a | neg a =>
    cases ha : v a <;> simp [BGate.eval, BGate.refs, ha, Occupied, Produces]
  | _ => simp [BGate.eval, BGate.refs, Occupied, Produces]

variable {x : Nat → Bool} {s : Store Bool}

private theorem push_port {z} (time : s.time = gs.length)
    (out : ∀ p, (∃ b, s.out p = some b) ↔ HasPort gs p) (he : g.eval x s.out = some z)
    (p : Nat) : (∃ b, (s.push g.refs z).out p = some b) ↔ HasPort (gs ++ [g]) p := by
  rw [hasPort_snoc]
  by_cases old : p < 2 * gs.length
  · rw [Store.push_old _ _ _ (by rw [time]; exact old), out, or_iff_left]
    exact fun prod => Nat.not_le_of_gt old prod.bounds.1
  have absent : ¬ HasPort gs p := fun h => old h.lt
  rw [or_iff_right absent, ← (eval_spec x s.out g).2 z he]
  simp only [Store.push, time, Occupied]
  by_cases hl : p = 2 * gs.length
  · subst p; simp
  by_cases hr : p = 2 * gs.length + 1
  · subst p; simp
  simp [hl, hr, out, absent]

private theorem snocInduction {motive : List BGate → Prop} (xs : List BGate)
    (nil : motive []) (snoc : ∀ ys y, motive ys → motive (ys ++ [y])) : motive xs := by
  suffices ∀ ys : List BGate, motive ys.reverse by simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => exact nil
  | cons y ys ih => simpa using snoc ys.reverse y ih

/-- The archive has exactly the syntactically produced ports, even after consumption. -/
theorem bRun_shape (run : bRun x gs = some s) :
    s.time = gs.length ∧ s.used = gs.flatMap BGate.refs ∧ s.used.Nodup ∧
    ∀ p, (∃ b, s.out p = some b) ↔ HasPort gs p := by
  induction gs using snocInduction generalizing s with
  | nil =>
    change some Store.empty = some s at run
    cases run
    simp [Store.empty, HasPort]
  | snoc gs g ih =>
    rw [bRun_snoc, Option.bind_eq_some_iff] at run
    obtain ⟨t, ht, step⟩ := run
    obtain ⟨time, used, _, out⟩ := ih ht
    obtain ⟨nd, _, z, he, rfl⟩ := Store.commit_some_iff.mp step
    exact ⟨by simp [time], by simp [used], nd, push_port time out he⟩

theorem bStep_iff_fresh (run : bRun x gs = some s) (g : BGate) :
    (∃ t, bStep x s g = some t) ↔ g.refs.Nodup ∧
    ∀ p ∈ g.refs, HasPort gs p ∧ p ∉ gs.flatMap BGate.refs := by
  obtain ⟨time, used, linear, out⟩ := bRun_shape run
  rw [← used]
  have eval := (eval_spec x s.out g).1
  constructor
  · rintro ⟨t, step⟩
    obtain ⟨nd, _, z, he, _⟩ := Store.commit_some_iff.mp step
    obtain ⟨_, distinct, disjoint⟩ := List.pairwise_append.mp nd
    exact ⟨distinct, fun p hp => ⟨(out p).mp (eval.mp ⟨z, he⟩ p hp),
      fun hu => disjoint p hu p hp rfl⟩⟩
  · rintro ⟨distinct, fresh⟩
    obtain ⟨z, he⟩ := eval.mpr fun p hp => (out p).mpr (fresh p hp).1
    refine ⟨s.push g.refs z, Store.commit_some_iff.mpr ⟨?_, ?_, z, he, rfl⟩⟩
    · exact List.pairwise_append.mpr ⟨linear, distinct,
        fun _ ha b hb hab => (fresh b hb).2 (hab ▸ ha)⟩
    · rw [time]
      exact fun p hp => (fresh p hp).1.lt

/-- Success is determined by row syntax alone, for every external assignment. -/
theorem bRun_iff_legal (x : Nat → Bool) (gs : List BGate) :
    (∃ s, bRun x gs = some s) ↔ Legal gs := by
  induction gs using snocInduction with
  | nil => exact iff_of_true ⟨Store.empty, rfl⟩ (by simp [Legal])
  | snoc gs g ih =>
    rw [bRun_snoc, legal_snoc, ← ih]
    cases run : bRun x gs with
    | none => simp
    | some s => simpa using bStep_iff_fresh run g

theorem bRun_isSome_iff_legal (x : Nat → Bool) (gs : List BGate) :
    (bRun x gs).isSome = true ↔ Legal gs := by
  rw [Option.isSome_iff_exists, bRun_iff_legal]

theorem bRun_none_iff_not_legal (x : Nat → Bool) (gs : List BGate) :
    bRun x gs = none ↔ ¬ Legal gs := by
  rw [← bRun_iff_legal x gs]
  cases bRun x gs <;> simp

example (k : Nat) : Legal [.input k, .input k, .cmp 0 2, .copy 5, .drop 4, .pad] :=
  (bRun_isSome_iff_legal (fun _ => false) _).mp rfl

example : ¬ Legal [.const true, .copy 1] :=
  (bRun_none_iff_not_legal (fun _ => false) _).mp rfl

example : ¬ Legal [.copy 2, .const true] :=
  (bRun_none_iff_not_legal (fun _ => false) _).mp rfl

example : ¬ Legal [.const false, .cmp 0 0] :=
  (bRun_none_iff_not_legal (fun _ => false) _).mp rfl

example : ¬ Legal [.const true, .drop 0, .neg 0] :=
  (bRun_none_iff_not_legal (fun _ => false) _).mp rfl

#print axioms Produces.bounds
#print axioms Legal.ref_lt
#print axioms HasPort.lt
#print axioms legal_snoc
#print axioms bRun_shape
#print axioms bStep_iff_fresh
#print axioms bRun_iff_legal
#print axioms bRun_isSome_iff_legal
#print axioms bRun_none_iff_not_legal

end CCV.Encoding
