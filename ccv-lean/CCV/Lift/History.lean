import CCV.Lift.Syntax

namespace CCV.Lift

open CCV.Model

variable {γ α V L : Type} {l : Lang}

/-- A payload history has no access to the logical or numerical evaluator.
The transition sees precisely the live inputs in reference order, and the
joint pair of fresh payloads in output order. -/
inductive History (refs : γ → List Nat) (T : γ → List L → List L → Prop) :
    List γ → Store L → Prop where
  | empty : History refs T [] Store.empty
  | snoc {gs : List γ} {d : Store L} {g : γ} {y : Pair L} :
      History refs T gs d → (refs g).Nodup → (∀ p ∈ refs g, d.Live p) →
      T g ((refs g).filterMap d.out) (outputs y) →
      History refs T (gs ++ [g]) (d.push (refs g) y)

variable {refs : γ → List Nat} {T : γ → List L → List L → Prop}
  {gs : List γ} {d : Store L}

namespace History

theorem time (h : History refs T gs d) : d.time = gs.length := by
  induction h with
  | empty => rfl
  | snoc _ _ _ _ ih => simp [ih]

theorem used (h : History refs T gs d) : d.used = gs.flatMap refs := by
  induction h with
  | empty => rfl
  | snoc _ _ _ _ ih => simp [ih]

theorem valid (h : History refs T gs d) : d.Valid := by
  induction h with
  | empty => exact Store.valid_empty
  | @snoc pre u g y _ distinct live _ ih =>
    constructor
    · intro p a ha
      rw [Store.push_time]
      by_cases hp : p < 2 * (u.time + 1)
      · exact hp
      have old : u.out p = some a := by
        simpa [Store.push, show p ≠ 2 * u.time by omega,
          show p ≠ 2 * u.time + 1 by omega] using ha
      have := ih.bound p a old
      omega
    · intro p hp
      have old : ∃ a, u.out p = some a := by
        rcases List.mem_append.mp hp with hu | hr
        · exact ih.usedOut p hu
        · exact (live p hr).1
      obtain ⟨a, ha⟩ := old
      exact ⟨a, (u.push_old _ _ (ih.bound p a ha)).trans ha⟩
    · apply List.pairwise_append.mpr
      exact ⟨ih.linear, distinct, fun _ hp q hq he => (live q hq).2 (he ▸ hp)⟩

theorem linear (h : History refs T gs d) : (gs.flatMap refs).Nodup :=
  h.used ▸ h.valid.linear

variable {g : γ} {hs : List γ}

private theorem previous {ls : List γ} (h : History refs T ls d) (he : ls = gs ++ [g]) :
    ∃ u y, History refs T gs u ∧ (∀ p ∈ refs g, u.Live p) ∧
      T g ((refs g).filterMap u.out) (outputs y) ∧ d = u.push (refs g) y := by
  cases h with
  | empty => simp at he
  | @snoc pre u b y prev _ live step =>
    have eq := congrArg List.reverse he
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons.injEq] at eq
    have : pre = gs := by simpa using congrArg List.reverse eq.2
    subst pre
    cases eq.1
    exact ⟨u, y, prev, live, step, rfl⟩

/-- Recover a prefix of this particular witness, without requiring `T` to
be deterministic. Its entire archive, not just its live list, is retained. -/
theorem initial (h : History refs T (gs ++ hs) d) :
    ∃ u, History refs T gs u ∧ ∀ p < 2 * gs.length, d.out p = u.out p := by
  suffices ∀ (tail : List γ) (v : Store L), History refs T (gs ++ tail.reverse) v →
      ∃ u, History refs T gs u ∧ ∀ p < 2 * gs.length, v.out p = u.out p from
    this hs.reverse d (by simpa using h)
  intro tail
  induction tail with
  | nil =>
    intro v hv
    exact ⟨v, by simpa using hv, fun _ _ => rfl⟩
  | cons g tail ih =>
    intro v hv
    rw [List.reverse_cons, ← List.append_assoc] at hv
    obtain ⟨w, y, hw, _, _, rfl⟩ := previous hv rfl
    obtain ⟨u, hu, old⟩ := ih w hw
    refine ⟨u, hu, fun p hp => (w.push_old _ _ ?_).trans (old p hp)⟩
    rw [hw.time, List.length_append]
    omega

private theorem full_length {ps : List Nat} {f : Nat → Option L}
    (h : ∀ p ∈ ps, ∃ a, f p = some a) : (ps.filterMap f).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, ha⟩ := h p (by simp)
    simp [ha, ih (fun q hq => h q (List.mem_cons_of_mem p hq))]

private theorem filterMap_eq {ps : List Nat} {f k : Nat → Option L}
    (h : ∀ p ∈ ps, f p = k p) : ps.filterMap f = ps.filterMap k := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h p (by simp),
      ih (fun q hq => h q (List.mem_cons_of_mem p hq))]

private theorem read_pair (d : Store L) (ps : List Nat) (y : Pair L) :
    ((d.push ps y).out (2 * d.time), (d.push ps y).out (2 * d.time + 1)) = y := by
  apply Prod.ext
  · exact d.push_left ps y
  · simp only [Store.push, ite_eq_right (Nat.succ_ne_self (2 * d.time)), ite_true]

/-- Audit an arbitrary transition in the final archive. No input is lost
through `filterMap`, and the paired outputs belong to that same transition. -/
theorem equation (h : History refs T (gs ++ g :: hs) d) :
    (∀ p ∈ refs g, p < 2 * gs.length ∧ ∃ a, d.out p = some a) ∧
    ((refs g).filterMap d.out).length = (refs g).length ∧
    T g ((refs g).filterMap d.out) (outputs (d.out (2 * gs.length), d.out (2 * gs.length + 1))) := by
  have hh : History refs T ((gs ++ [g]) ++ hs) d := by simpa using h
  obtain ⟨v, hv, old⟩ := hh.initial
  obtain ⟨u, y, hu, live, step, rfl⟩ := previous hv rfl
  simp only [List.length_append, List.length_singleton, ← hu.time] at old ⊢
  have earlier : ∀ p ∈ refs g, p < 2 * u.time := by
    intro p hp
    obtain ⟨a, ha⟩ := (live p hp).1
    exact hu.valid.bound p a ha
  have eq : ∀ p ∈ refs g, d.out p = u.out p := by
    intro p hp
    have hl := earlier p hp
    exact (old p (by omega)).trans (u.push_old _ _ hl)
  have present : ∀ p ∈ refs g, ∃ a, d.out p = some a := by
    intro p hp
    rw [eq p hp]
    exact (live p hp).1
  refine ⟨fun p hp => ⟨earlier p hp, present p hp⟩, full_length present, ?_⟩
  rw [old (2 * u.time) (by omega), old (2 * u.time + 1) (by omega), read_pair, filterMap_eq eq]
  exact step

end History

/-- Address-free replacement on the live multiset, with a chronological log
of all outputs. A discard removes entries only from the first list. -/
inductive Evolution (T : γ → List L → List L → Prop) :
    List γ → List L → List L → Prop where
  | empty : Evolution T [] [] []
  | snoc {gs : List γ} {g : γ} {before past xs rest ys after : List L} :
      Evolution T gs before past → before.Perm (xs ++ rest) → T g xs ys →
      after.Perm (rest ++ ys) → Evolution T (gs ++ [g]) after (past ++ ys)

/-- Each wire may represent a list of slots. Expansion preserves occurrences,
including repeated equal slot values and slots in earlier log entries. -/
theorem Evolution.expand {S : Type} {U : γ → List S → List S → Prop} {now past : List L}
    (h : Evolution T gs now past) (slots : L → List S)
    (localStep : ∀ g xs ys, T g xs ys → U g (xs.flatMap slots) (ys.flatMap slots)) :
    Evolution U gs (now.flatMap slots) (past.flatMap slots) := by
  induction h with
  | empty => exact .empty
  | @snoc pre g before log xs rest ys after _ split step join ih =>
    rw [List.flatMap_append]
    refine .snoc (rest := rest.flatMap slots) ih ?_ (localStep _ _ _ step) ?_
    · simpa only [List.flatMap_append] using List.Perm.flatMap_right slots split
    · simpa only [List.flatMap_append] using List.Perm.flatMap_right slots join

/-- A bound valid for every live list at every prefix controls the entire
archive, even if the last gate drops the last live slot. -/
theorem Evolution.was_active {now past : List L} (h : Evolution T gs now past)
    {a : L} (ha : a ∈ past) :
    ∃ pre post live log, gs = pre ++ post ∧ Evolution T pre live log ∧ log <+: past ∧ a ∈ live := by
  induction h with
  | empty => contradiction
  | @snoc pre g before log xs rest ys after prev split step join ih =>
    rcases List.mem_append.mp ha with old | fresh
    · obtain ⟨us, vs, live, past, rfl, tr, ⟨ts, rfl⟩, mem⟩ := ih old
      exact ⟨us, vs ++ [g], live, past, List.append_assoc .., tr,
        ⟨ts ++ ys, (List.append_assoc ..).symm⟩, mem⟩
    · exact ⟨pre ++ [g], [], after, log ++ ys, (List.append_nil _).symm,
        .snoc prev split step join, ⟨[], List.append_nil _⟩,
        join.mem_iff.mpr (List.mem_append.mpr (.inr fresh))⟩

namespace History

private def usedAt : List Nat → Nat → Bool
  | [], _ => false
  | q :: ps, p => if p = q then true else usedAt ps p

private theorem usedAt_iff {ps : List Nat} {p : Nat} : usedAt ps p = true ↔ p ∈ ps := by
  induction ps with
  | nil => constructor <;> intro h <;> cases h
  | cons q ps ih =>
    rw [usedAt, List.mem_cons]
    split
    · rename_i h
      exact ⟨fun _ => .inl h, fun _ => rfl⟩
    · rename_i h
      exact ⟨fun he => .inr (ih.mp he), fun he => ih.mpr (he.resolve_left h)⟩

private theorem usedAt_append {p : Nat} {ps : List Nat} (us : List Nat) (h : p ∉ ps) :
    usedAt (us ++ ps) p = usedAt us p := by
  induction us with
  | nil =>
    cases e : usedAt ps p with
    | false => exact e
    | true => exact False.elim (h (usedAt_iff.mp e))
  | cons q us ih => rw [List.cons_append, usedAt, usedAt, ih]

private def unspent (d : Store L) (p : Nat) : Option L :=
  if usedAt d.used p then none else d.out p

private theorem free {p : Nat} (hp : p ∉ d.used) : unspent d p = d.out p :=
  ite_eq_right (fun h => hp (usedAt_iff.mp h))

private theorem spent {p : Nat} (hp : p ∈ d.used) : unspent d p = none :=
  ite_eq_left (usedAt_iff.mpr hp)

def active (d : Store L) : List L := (List.range (2 * d.time)).filterMap (unspent d)

def saved (d : Store L) : List L := (List.range (2 * d.time)).filterMap d.out

theorem mem_saved (h : History refs T gs d) (a : L) :
    a ∈ saved d ↔ ∃ p, d.out p = some a := by
  rw [saved, List.mem_filterMap]
  exact ⟨fun ⟨p, _, ha⟩ => ⟨p, ha⟩,
    fun ⟨p, ha⟩ => ⟨p, List.mem_range.mpr (h.valid.bound p a ha), ha⟩⟩

theorem mem_active (h : History refs T gs d) (a : L) :
    a ∈ active d ↔ ∃ p, d.out p = some a ∧ p ∉ d.used := by
  rw [active, List.mem_filterMap]
  constructor
  · rintro ⟨p, _, hp⟩
    have hu : p ∉ d.used := fun h => by rw [spent h] at hp; contradiction
    exact ⟨p, (free hu).symm.trans hp, hu⟩
  · rintro ⟨p, ha, hu⟩
    exact ⟨p, List.mem_range.mpr (h.valid.bound p a ha), (free hu).trans ha⟩

private theorem extend (n : Nat) (f : Nat → Option L) :
    (List.range (2 * (n + 1))).filterMap f =
      (List.range (2 * n)).filterMap f ++ outputs (f (2 * n), f (2 * n + 1)) := by
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ]
  cases hl : f (2 * n) <;> cases hr : f (2 * n + 1) <;> simp [outputs, hl, hr]

theorem saved_push (d : Store L) (ps : List Nat) (y : Pair L) :
    saved (d.push ps y) = saved d ++ outputs y := by
  rw [saved, Store.push_time, extend, read_pair]
  exact congrArg (· ++ outputs y) (filterMap_eq (fun _ hp =>
    d.push_old ps y (List.mem_range.mp hp)))

private theorem addresses {n : Nat} : (List.range n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ]
    apply List.pairwise_append.mpr
    refine ⟨ih, by simp, ?_⟩
    intro p hp q hq
    obtain rfl := List.mem_singleton.mp hq
    exact Nat.ne_of_lt (List.mem_range.mp hp)

private theorem extract {p : Nat} {ps : List Nat} (h : p ∈ ps) :
    ∃ tail, ps.Perm (p :: tail) := by
  induction h with
  | head => exact ⟨_, .refl _⟩
  | tail q _ ih =>
    obtain ⟨tail, perm⟩ := ih
    exact ⟨q :: tail, (List.Perm.cons q perm).trans (.swap ..)⟩

/-- Select by distinct address, never by equality of payloads. -/
private theorem select {all ps : List Nat} (ha : all.Nodup) (hd : ps.Nodup)
    (inside : ∀ p ∈ ps, p ∈ all) :
    ∃ rest, all.Perm (ps ++ rest) ∧ ∀ p ∈ rest, p ∈ all ∧ p ∉ ps := by
  induction ps generalizing all with
  | nil => exact ⟨all, .refl _, fun p hp => ⟨hp, by simp⟩⟩
  | cons p ps ih =>
    obtain ⟨fresh, hn⟩ := List.nodup_cons.mp hd
    obtain ⟨tail, take⟩ := extract (inside p (by simp))
    obtain ⟨absent, nd⟩ := List.nodup_cons.mp (take.nodup_iff.mp ha)
    have rem : ∀ q ∈ ps, q ∈ tail := by
      intro q hq
      have mem := take.mem_iff.mp (inside q (List.mem_cons_of_mem p hq))
      exact (List.mem_cons.mp mem).resolve_left (fun he => fresh (he ▸ hq))
    obtain ⟨rest, perm, keep⟩ := ih nd hn rem
    refine ⟨rest, take.trans (.cons p perm), ?_⟩
    intro q hq
    obtain ⟨hq', notin⟩ := keep q hq
    have ne : q ≠ p := fun he => absent (he ▸ hq')
    exact ⟨take.mem_iff.mpr (List.mem_cons_of_mem p hq'), by simp [ne, notin]⟩

private theorem discard {ps : List Nat} {f : Nat → Option L} (h : ∀ p ∈ ps, f p = none) :
    ps.filterMap f = [] := by simpa using h

/-- The consumed part and the live part account for all output occurrences,
with their multiplicities, even when many payloads have the same value. -/
theorem partition (h : History refs T gs d) :
    (saved d).Perm (d.used.filterMap d.out ++ active d) := by
  have inside : ∀ p ∈ d.used, p ∈ List.range (2 * d.time) := by
    intro p hp
    obtain ⟨a, ha⟩ := h.valid.usedOut p hp
    exact List.mem_range.mpr (h.valid.bound p a ha)
  obtain ⟨rs, perm, keep⟩ := select addresses h.valid.linear inside
  have removed : d.used.filterMap (unspent d) = [] := discard (fun _ hp => spent hp)
  have same : rs.filterMap (unspent d) = rs.filterMap d.out :=
    filterMap_eq (fun p hp => free (keep p hp).2)
  have parts := List.Perm.filterMap (unspent d) perm
  rw [List.filterMap_append, removed, List.nil_append, same] at parts
  have total := List.Perm.filterMap d.out perm
  rw [List.filterMap_append] at total
  exact total.trans (List.Perm.append_left _ parts.symm)

theorem replace_active {ps : List Nat} (y : Pair L) (hv : d.Valid) (hd : ps.Nodup)
    (live : ∀ p ∈ ps, d.Live p) :
    ∃ rest, (active d).Perm (ps.filterMap d.out ++ rest) ∧
      (active (d.push ps y)).Perm (rest ++ outputs y) := by
  have earlier : ∀ p ∈ ps, p < 2 * d.time := by
    intro p hp
    obtain ⟨a, ha⟩ := (live p hp).1
    exact hv.bound p a ha
  obtain ⟨rs, perm, keep⟩ := select addresses hd (fun p hp =>
    List.mem_range.mpr (earlier p hp))
  refine ⟨rs.filterMap (unspent d), ?_, ?_⟩
  · have sel : ps.filterMap (unspent d) = ps.filterMap d.out :=
      filterMap_eq (fun p hp => free (live p hp).2)
    simpa only [active, List.filterMap_append, sel] using List.Perm.filterMap (unspent d) perm
  · have fresh : ∀ p, 2 * d.time ≤ p → unspent (d.push ps y) p = (d.push ps y).out p := by
      intro p hp
      apply free
      intro used
      rcases List.mem_append.mp used with hu | hr
      · obtain ⟨a, ha⟩ := hv.usedOut p hu
        exact Nat.not_lt_of_ge hp (hv.bound p a ha)
      · exact Nat.not_lt_of_ge hp (earlier p hr)
    have removed : ps.filterMap (unspent (d.push ps y)) = [] :=
      discard (fun _ hp => spent (List.mem_append.mpr (.inr hp)))
    have same : rs.filterMap (unspent (d.push ps y)) = rs.filterMap (unspent d) := by
      apply filterMap_eq
      intro p hp
      obtain ⟨old, away⟩ := keep p hp
      rw [unspent, unspent, Store.push_used, usedAt_append d.used away,
        d.push_old ps y (List.mem_range.mp old)]
    have parts := List.Perm.filterMap (unspent (d.push ps y)) perm
    rw [List.filterMap_append, removed, List.nil_append, same] at parts
    rw [active, Store.push_time, extend, fresh _ (Nat.le_refl _), fresh _ (Nat.le_succ _), read_pair]
    exact List.Perm.append_right (outputs y) parts

/-- Forgetting the addresses leaves a genuine sequence of local replacements,
with no duplication of the part not selected. -/
theorem evolution (h : History refs T gs d) : Evolution T gs (active d) (saved d) := by
  induction h with
  | empty => exact .empty
  | @snoc pre u g y prev distinct live step ih =>
    obtain ⟨rest, take, put⟩ := replace_active y prev.valid distinct live
    rw [saved_push]
    exact .snoc ih take step put

theorem mem_saved_slot {S : Type} (h : History refs T gs d) (slots : L → List S) (a : S) :
    a ∈ (saved d).flatMap slots ↔ ∃ p c, d.out p = some c ∧ a ∈ slots c := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, ha⟩
    obtain ⟨p, hp⟩ := (h.mem_saved c).mp hc
    exact ⟨p, c, hp, ha⟩
  · rintro ⟨p, c, hp, ha⟩
    exact ⟨c, (h.mem_saved c).mpr ⟨p, hp⟩, ha⟩

end History

variable {K : Kernel γ α} {s : Store α} {emit : γ → Block l} {A : Alg l V}
  {P : α → V → L → Prop}

theorem History.numeric_snoc (K : Kernel γ α) (emit : γ → Block l) (A : Alg l V)
    (gs : List γ) (g : γ) : numeric K emit A (gs ++ [g]) =
      (numeric K emit A gs).push (K.refs g) (Block.eval (emit g) A (numeric K emit A gs).out) := by
  simp [numeric, List.foldl_append]

theorem History.numeric_shape (h : K.Trace gs s) (emit : γ → Block l) (A : Alg l V) :
    (numeric K emit A gs).time = s.time ∧ (numeric K emit A gs).used = s.used := by
  induction h with
  | empty => exact ⟨rfl, rfl⟩
  | snoc _ _ ih => simp [History.numeric_snoc, ih.1, ih.2]

theorem History.numeric_prefix (h : K.Trace gs s) (emit : γ → Block l) (A : Alg l V)
    (hs : List γ) (p : Nat) (hp : p < 2 * gs.length) :
    (numeric K emit A (gs ++ hs)).out p = (numeric K emit A gs).out p := by
  let f := fun (v : Store V) g => v.push (K.refs g) (Block.eval (emit g) A v.out)
  have retain : ∀ v : Store V, p < 2 * v.time → (hs.foldl f v).out p = v.out p := by
    induction hs with
    | nil => exact fun _ _ => rfl
    | cons g hs ih =>
      intro v hv
      exact (ih (f v g) (by simp [f]; omega)).trans (v.push_old _ _ hv)
  unfold numeric
  rw [List.foldl_append]
  exact retain (numeric K emit A gs) (by rw [(History.numeric_shape h emit A).1, h.time]; exact hp)

theorem Expr.eval_congr (e : Expr l) (A : Alg l V) {v w : Nat → Option V}
    (eq : ∀ p ∈ e.refs, v p = w p) : e.eval A v = e.eval A w := by
  induction e with
  | port p => exact eq p (by simp [refs])
  | src => rfl
  | un a e ih => rw [eval, eval, ih eq]
  | bin a e f left right =>
    rw [eval, eval, left (fun p hp => eq p (List.mem_append.mpr (.inl hp))),
      right (fun p hp => eq p (List.mem_append.mpr (.inr hp)))]

theorem Block.eval_congr (b : Block l) (A : Alg l V) {v w : Nat → Option V}
    (eq : ∀ p ∈ b.refs, v p = w p) : b.eval A v = b.eval A w := by
  have side : ∀ e : Option (Expr l), (∀ p ∈ e.elim [] Expr.refs, v p = w p) →
      (e.bind fun u => u.eval A v) = (e.bind fun u => u.eval A w) := by
    rintro (_ | e) h
    · rfl
    · exact e.eval_congr A h
  exact Prod.ext (side b.1 (fun p hp => eq p (List.mem_append.mpr (.inl hp))))
    (side b.2 (fun p hp => eq p (List.mem_append.mpr (.inr hp))))

/-- Under the reference discipline, a block evaluated against the final
archive gives exactly its two original numerical output cells. -/
theorem History.numeric_equation {g : γ} {hs : List γ} (h : K.Trace (gs ++ g :: hs) s)
    (scope : Scoped K emit) (A : Alg l V) :
    Block.eval (emit g) A (numeric K emit A (gs ++ g :: hs)).out =
      ((numeric K emit A (gs ++ g :: hs)).out (2 * gs.length),
       (numeric K emit A (gs ++ g :: hs)).out (2 * gs.length + 1)) := by
  obtain ⟨u, hu, _⟩ := h.initial
  have hh : K.Trace ((gs ++ [g]) ++ hs) s := by simpa using h
  obtain ⟨v, hv, _⟩ := hh.initial
  have older : ∀ p ∈ K.refs g, p < 2 * gs.length := by
    have adv := hv.exec
    rw [Kernel.exec_snoc, hu.exec] at adv
    obtain ⟨z, e, _⟩ := Kernel.event_of_advance (g := g) hu.valid adv
    rw [← hu.time]
    exact fun _ => e.earlier
  have keep := History.numeric_prefix hv emit A hs
  simp only [List.append_assoc, List.singleton_append, List.length_append,
    List.length_singleton, History.numeric_snoc] at keep
  have time := (History.numeric_shape hu emit A).1.trans hu.time
  rw [Block.eval_congr (emit g) A (fun p hp =>
        History.numeric_prefix hu emit A (g :: hs) p (older p (scope g p hp))),
      keep (2 * gs.length) (by omega), keep (2 * gs.length + 1) (by omega),
      ← time, History.read_pair]

theorem Linked.witness {x v d} (h : Linked P x v d) {a} (ha : x = some a) :
    ∃ b c, v = some b ∧ d = some c ∧ P a b c := by
  subst x
  cases h with
  | present hp => exact ⟨_, _, rfl, rfl, hp⟩

/-- Only the certificates are existential. The numerical values are exactly
the fold of the fixed templates, also at ports that have since been consumed. -/
theorem lift_history (h : K.Trace gs s) (rule : Local K emit A P T) :
    ∃ d : Store L, History K.refs T gs d ∧
      ∀ p, Linked P (s.out p) ((numeric K emit A gs).out p) (d.out p) := by
  induction h with
  | empty => exact ⟨Store.empty, .empty, fun _ => .absent⟩
  | @snoc pre u g z prev e ih =>
    obtain ⟨d, hd, link⟩ := ih
    have inputs : ∀ p ∈ K.refs g, ∃ a b c, u.out p = some a ∧
        (numeric K emit A pre).out p = some b ∧ d.out p = some c ∧ P a b c := by
      intro p hp
      obtain ⟨a, ha⟩ := (e.live p hp).1
      obtain ⟨b, c, hb, hc, cert⟩ := (link p).witness ha
      exact ⟨a, b, c, ha, hb, hc, cert⟩
    obtain ⟨y, left, right, step⟩ := rule g u.out z e.result _ _ inputs
    have live : ∀ p ∈ K.refs g, d.Live p := by
      intro p hp
      obtain ⟨_, _, c, _, _, hc, _⟩ := inputs p hp
      exact ⟨⟨c, hc⟩, by rw [hd.used, ← prev.used]; exact (e.live p hp).2⟩
    refine ⟨d.push (K.refs g) y, .snoc hd e.distinct live step, ?_⟩
    intro p
    rw [History.numeric_snoc]
    have ht := (History.numeric_shape prev emit A).1
    simp only [Store.push, ht, hd.time, prev.time]
    split
    · exact left
    · split
      · exact right
      · exact link p

#print axioms lift_history
#print axioms History.linear
#print axioms History.initial
#print axioms History.partition
#print axioms History.mem_active
#print axioms History.mem_saved_slot
#print axioms History.replace_active
#print axioms History.equation
#print axioms History.numeric_equation
#print axioms History.evolution
#print axioms Evolution.expand
#print axioms Evolution.was_active

end CCV.Lift
