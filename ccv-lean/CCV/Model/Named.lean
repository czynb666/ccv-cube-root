import CCV.Model.Machine

namespace CCV.Model.Named

variable {w : Nat}

/-- The two assignments read the same old wire vector. -/
def step (v : Fin w → Bool) (g : Fin w × Fin w) (i : Fin w) : Bool :=
  if i = g.1 then v g.1 && v g.2 else if i = g.2 then v g.1 || v g.2 else v i

@[simp] theorem step_self (v : Fin w → Bool) (a : Fin w) : step v (a, a) = v := by
  funext i
  by_cases h : i = a <;> simp [step, h]

def run (v : Fin w → Bool) (cs : List (Fin w × Fin w)) : Fin w → Bool :=
  cs.foldl step v

theorem run_snoc (v : Fin w → Bool) (cs : List (Fin w × Fin w)) (g : Fin w × Fin w) :
    run v (cs ++ [g]) = step (run v cs) g := by
  simp [run, List.foldl_append]

def count (cs : List (Fin w × Fin w)) : Nat :=
  cs.countP (fun g => g.1 != g.2)

theorem count_le_length (cs : List (Fin w × Fin w)) : count cs ≤ cs.length := by
  exact List.countP_le_length

theorem count_snoc (cs : List (Fin w × Fin w)) (a b : Fin w) :
    count (cs ++ [(a, b)]) = if a = b then count cs else count cs + 1 := by
  by_cases h : a = b <;> simp [count, List.countP_append, h]

theorem snocInduction {α : Type} {motive : List α → Prop} (xs : List α)
    (nil : motive []) (snoc : ∀ ys y, motive ys → motive (ys ++ [y])) : motive xs := by
  suffices ∀ ys : List α, motive ys.reverse by simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => exact nil
  | cons y ys ih => simpa using snoc ys.reverse y ih

private structure Wiring (w : Nat) where
  rev : List BGate
  loc : Fin w → Nat

private def advance (d : Wiring w) (g : Fin w × Fin w) : Wiring w :=
  if g.1 = g.2 then d else
    let p := 2 * (w + d.rev.length)
    { rev := .cmp (d.loc g.1) (d.loc g.2) :: d.rev
      loc := fun i => if i = g.1 then p else if i = g.2 then p + 1 else d.loc i }

private def wiring (cs : List (Fin w × Fin w)) : Wiring w :=
  cs.foldl advance ⟨[], fun i => 2 * i.val⟩

/-- Each wire gets its own load, even when external indices coincide. -/
def compile (src : Fin w → Nat) (cs : List (Fin w × Fin w)) : List BGate :=
  (List.ofFn src).map BGate.input ++ (wiring cs).rev.reverse

/-- The latest output slot of wire `i`, independent of the external bits. -/
def port (cs : List (Fin w × Fin w)) (i : Fin w) : Nat := (wiring cs).loc i

def emit (cs : List (Fin w × Fin w)) (g : Fin w × Fin w) : List BGate :=
  if g.1 = g.2 then [] else [.cmp (port cs g.1) (port cs g.2)]

private theorem wiring_snoc (cs : List (Fin w × Fin w)) (g : Fin w × Fin w) :
    wiring (cs ++ [g]) = advance (wiring cs) g := by
  simp [wiring, List.foldl_append]

private theorem wiring_length (cs : List (Fin w × Fin w)) : (wiring cs).rev.length = count cs := by
  induction cs using snocInduction with
  | nil => rfl
  | snoc cs g ih =>
    obtain ⟨a, b⟩ := g
    rw [wiring_snoc, count_snoc]
    by_cases h : a = b <;> simp [advance, h, ih]

theorem compile_snoc (src : Fin w → Nat) (cs : List (Fin w × Fin w)) (g : Fin w × Fin w) :
    compile src (cs ++ [g]) = compile src cs ++ emit cs g := by
  unfold compile
  rw [wiring_snoc]
  by_cases h : g.1 = g.2 <;> simp [advance, emit, h, port]

@[simp] theorem port_nil (i : Fin w) : port [] i = 2 * i.val := rfl

theorem port_snoc (cs : List (Fin w × Fin w)) (a b i : Fin w) :
    port (cs ++ [(a, b)]) i =
      if a = b then port cs i else if i = a then 2 * (w + count cs)
      else if i = b then 2 * (w + count cs) + 1 else port cs i := by
  unfold port
  rw [wiring_snoc]
  by_cases h : a = b <;> simp [advance, h, wiring_length]

theorem compile_length (src : Fin w → Nat) (cs : List (Fin w × Fin w)) :
    (compile src cs).length = w + count cs := by
  simp [compile, wiring_length]

theorem compile_count (src : Fin w → Nat) (cs : List (Fin w × Fin w)) :
    (compile src cs).countP BGate.isCmp = count cs := by
  induction cs using snocInduction with
  | nil =>
    change ((List.ofFn src).map BGate.input ++ []).countP BGate.isCmp = 0
    simp [Function.comp_def, BGate.isCmp]
  | snoc cs g ih =>
    obtain ⟨a, b⟩ := g
    rw [compile_snoc, List.countP_append, ih, count_snoc]
    by_cases h : a = b <;> simp [emit, h, BGate.isCmp]

theorem port_lt (cs : List (Fin w × Fin w)) (i : Fin w) : port cs i < 2 * (w + count cs) := by
  induction cs using snocInduction with
  | nil => change 2 * i.val < 2 * (w + 0); omega
  | snoc cs g ih =>
    obtain ⟨a, b⟩ := g
    rw [port_snoc, count_snoc]
    split
    · exact ih
    · split
      · omega
      · split <;> omega

theorem port_injective (cs : List (Fin w × Fin w)) {i j : Fin w}
    (h : port cs i = port cs j) : i = j := by
  induction cs using snocInduction with
  | nil => simp only [port_nil] at h; omega
  | snoc cs g ih =>
    obtain ⟨a, b⟩ := g
    have hi := port_lt cs i
    have hj := port_lt cs j
    rw [port_snoc, port_snoc] at h
    repeat' split at h
    all_goals first | exact ih h | omega

def Writes (i : Fin w) (g : Fin w × Fin w) : Prop :=
  g.1 ≠ g.2 ∧ (i = g.1 ∨ i = g.2)

theorem port_unchanged (cs ds : List (Fin w × Fin w)) (i : Fin w)
    (h : ∀ g ∈ ds, ¬ Writes i g) : port (cs ++ ds) i = port cs i := by
  induction ds using snocInduction with
  | nil => simp
  | snoc ds g ih =>
    obtain ⟨a, b⟩ := g
    have old : ∀ g ∈ ds, ¬ Writes i g := fun g hg => h g (by simp [hg])
    have new : ¬ Writes i (a, b) := h _ (by simp)
    rw [← List.append_assoc, port_snoc, ih old]
    by_cases ab : a = b
    · simp [ab]
    · have ia : i ≠ a := fun e => new ⟨ab, .inl e⟩
      have ib : i ≠ b := fun e => new ⟨ab, .inr e⟩
      simp [ia, ib]

/-- An independent last-write test for predecessor and query addresses. -/
theorem port_iff (cs : List (Fin w × Fin w)) (i : Fin w) (p : Nat) :
    port cs i = p ↔
      ((∀ g ∈ cs, ¬ Writes i g) ∧ p = 2 * i.val) ∨
      ∃ pre a b post, cs = pre ++ [(a, b)] ++ post ∧ Writes i (a, b) ∧
        (∀ g ∈ post, ¬ Writes i g) ∧ p = 2 * (w + count pre) + (if i = a then 0 else 1) := by
  have at_write (pre : List (Fin w × Fin w)) (a b : Fin w) (hw : Writes i (a, b)) :
      port (pre ++ [(a, b)]) i = 2 * (w + count pre) + (if i = a then 0 else 1) := by
    obtain ⟨hab, hi⟩ := hw
    change a ≠ b at hab
    rcases hi with rfl | rfl <;> simp [port_snoc, hab, Ne.symm hab]
  constructor
  · rintro rfl
    induction cs using snocInduction with
    | nil => exact .inl ⟨by simp, rfl⟩
    | snoc cs g ih =>
      obtain ⟨a, b⟩ := g
      by_cases hw : Writes i (a, b)
      · exact .inr ⟨cs, a, b, [], by simp, hw, by simp, at_write cs a b hw⟩
      · rw [port_unchanged cs [(a, b)] i (by simpa using hw)]
        have extend {ds : List (Fin w × Fin w)} (hn : ∀ g ∈ ds, ¬ Writes i g) :
            ∀ g ∈ ds ++ [(a, b)], ¬ Writes i g := by
          intro g hg
          rcases List.mem_append.mp hg with old | new
          · exact hn _ old
          · rw [List.mem_singleton.mp new]
            exact hw
        rcases ih with ⟨hn, he⟩ | ⟨pre, u, v, post, hc, hu, hn, he⟩
        · exact .inl ⟨extend hn, he⟩
        · exact .inr ⟨pre, u, v, post ++ [(a, b)], by rw [hc, List.append_assoc],
            hu, extend hn, he⟩
  · rintro (⟨hn, rfl⟩ | ⟨pre, a, b, post, rfl, hw, hn, rfl⟩)
    · simpa using port_unchanged [] cs i hn
    · rw [port_unchanged _ _ _ hn, at_write pre a b hw]

theorem compile_prefix (src : Fin w → Nat) (cs ds : List (Fin w × Fin w)) :
    ∃ gs, compile src (cs ++ ds) = compile src cs ++ gs := by
  induction ds using snocInduction with
  | nil => exact ⟨[], by simp⟩
  | snoc ds g ih =>
    obtain ⟨gs, h⟩ := ih
    exact ⟨gs ++ emit (cs ++ ds) g, by rw [← List.append_assoc, compile_snoc, h, List.append_assoc]⟩

theorem bounds (src : Fin w → Nat) (cs : List (Fin w × Fin w)) :
    (compile src cs).length ≤ w + cs.length ∧
    (compile src cs).countP BGate.isCmp ≤ cs.length ∧
    ∀ t i, port (cs.take t) i < 2 * (compile src cs).length := by
  rw [compile_length, compile_count]
  refine ⟨Nat.add_le_add_left (count_le_length cs) _, count_le_length cs, ?_⟩
  intro t i
  have hp := port_lt (cs.take t) i
  have hc : count (cs.take t) + count (cs.drop t) = count cs := by
    unfold count
    rw [← List.countP_append, List.take_append_drop]
  omega

theorem load_inputs (x : Nat → Bool) (ns : List Nat) :
    ∃ s, bRun x (ns.map BGate.input) = some s ∧ s.time = ns.length ∧ s.used = [] ∧
      ∀ (i : Nat) (hi : i < ns.length), s.out (2 * i) = some (x ns[i]) := by
  induction ns using snocInduction with
  | nil => exact ⟨Store.empty, rfl, rfl, rfl, by simp⟩
  | snoc ns n ih =>
    obtain ⟨s, hr, ht, hu, ho⟩ := ih
    let ys : Option Bool × Option Bool := (some (x n), none)
    refine ⟨s.push [] ys, ?_, by simp [ht], by simp [hu], ?_⟩
    · rw [List.map_append, List.map_singleton, bRun_snoc, hr]
      change bStep x s (.input n) = _
      exact Store.commit_some_iff.mpr ⟨by simp [hu, BGate.refs], by simp [BGate.refs], ys, rfl, rfl⟩
    · intro i hi
      by_cases h : i < ns.length
      · rw [s.push_old _ _ (p := 2 * i) (by omega), List.getElem_append_left h, ho i h]
      · simp only [List.length_append, List.length_singleton] at hi
        have he : i = s.time := by omega
        subst i
        rw [s.push_left, List.getElem_append_right (by omega)]
        simp [ys, ht]

/-- All current wire ports still have their unique use available. -/
structure Matches (cs : List (Fin w × Fin w)) (v : Fin w → Bool) (s : Store Bool) : Prop where
  time : s.time = w + count cs
  nodup : s.used.Nodup
  past : ∀ p ∈ s.used, p < 2 * s.time
  live : ∀ i, port cs i ∉ s.used
  value : ∀ i, s.out (port cs i) = some (v i)

theorem Matches.bound {cs : List (Fin w × Fin w)} {v s} (h : Matches cs v s) (i : Fin w) :
    port cs i < 2 * s.time := h.time.symm ▸ port_lt cs i

theorem initial (x : Nat → Bool) (src : Fin w → Nat) :
    ∃ s, bRun x (compile src []) = some s ∧ Matches [] (fun i => x (src i)) s := by
  obtain ⟨s, hr, ht, hu, ho⟩ := load_inputs x (List.ofFn src)
  refine ⟨s, ?_, ?_, by simp [hu], by simp [hu], by simp [hu], ?_⟩
  · simpa [compile, wiring] using hr
  · simpa [count] using ht
  · intro i
    simpa using ho i.val (by simp)

theorem Matches.cmp {cs : List (Fin w × Fin w)} {v s} (h : Matches cs v s)
    (x : Nat → Bool) {a b : Fin w} (ab : a ≠ b) :
    ∃ t, bStep x s (.cmp (port cs a) (port cs b)) = some t ∧
      Matches (cs ++ [(a, b)]) (step v (a, b)) t := by
  let ps := [port cs a, port cs b]
  let ys := (some (v a && v b), some (v a || v b))
  have diff : port cs a ≠ port cs b := fun e => ab (port_injective cs e)
  have fresh : (s.used ++ ps).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨h.nodup, by simp [ps, diff], ?_⟩
    intro p hp q hq he
    subst p
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact h.live a hp
    · exact h.live b hp
  have earlier : ∀ p ∈ ps, p < 2 * s.time := by simp [ps, h.bound]
  have used : ∀ p ∈ s.used ++ ps, p < 2 * s.time := by
    intro p hp
    exact (List.mem_append.mp hp).elim (h.past p) (earlier p)
  refine ⟨s.push ps ys, ?_, ?_, fresh, ?_, ?_, ?_⟩
  · apply Store.commit_some_iff.mpr
    exact ⟨fresh, earlier, ys, by simp [BGate.eval, h.value, ys], rfl⟩
  · simp [count_snoc, ab, h.time, Nat.add_assoc]
  · intro p hp
    have := used p hp
    rw [Store.push_time]
    omega
  · intro i hi
    rw [Store.push_used, port_snoc, ite_eq_right ab, ← h.time] at hi
    split at hi
    · have := used _ hi
      omega
    · split at hi
      · have := used _ hi
        omega
      · rename_i ia ib
        rcases List.mem_append.mp hi with old | new
        · exact h.live i old
        · simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at new
          exact new.elim (fun e => ia (port_injective cs e)) (fun e => ib (port_injective cs e))
  · intro i
    rw [port_snoc, ite_eq_right ab, ← h.time]
    by_cases ia : i = a
    · subst i
      simp [step, ys]
    · by_cases ib : i = b
      · subst i
        simp [step, ys, ia]
      · rw [ite_eq_right ia, ite_eq_right ib, Store.push_old _ _ _ (h.bound i), h.value]
        simp [step, ia, ib]

theorem Matches.snoc {cs : List (Fin w × Fin w)} {v s} (h : Matches cs v s)
    (x : Nat → Bool) (g : Fin w × Fin w) :
    ∃ t, (emit cs g).foldlM (bStep x) s = some t ∧ Matches (cs ++ [g]) (step v g) t := by
  obtain ⟨a, b⟩ := g
  by_cases ab : a = b
  · subst b
    rw [step_self]
    exact ⟨s, by simp [emit], by simp [count_snoc, h.time], h.nodup, h.past,
      by simp [port_snoc, h.live], by simp [port_snoc, h.value]⟩
  · obtain ⟨t, ht, hm⟩ := h.cmp x ab
    exact ⟨t, by simp [emit, ab, ht], hm⟩

theorem simulate (x : Nat → Bool) (src : Fin w → Nat) (cs : List (Fin w × Fin w)) :
    ∃ s, bRun x (compile src cs) = some s ∧ Matches cs (run (fun i => x (src i)) cs) s := by
  induction cs using snocInduction with
  | nil => exact initial x src
  | snoc cs g ih =>
    obtain ⟨s, hs, hm⟩ := ih
    obtain ⟨t, ht, hm'⟩ := hm.snoc x g
    rw [compile_snoc, bRun_append, hs, run_snoc]
    exact ⟨t, ht, hm'⟩

theorem correct (x : Nat → Bool) (src : Fin w → Nat) (cs : List (Fin w × Fin w)) :
    ∃ s, bRun x (compile src cs) = some s ∧ s.time = w + count cs ∧
      ∀ i, s.out (port cs i) = some (run (fun j => x (src j)) cs i) := by
  obtain ⟨s, hs, hm⟩ := simulate x src cs
  exact ⟨s, hs, hm.time, hm.value⟩

/-- Time `t` counts original records, including self-pairs. This reads the final
    archive, not a live copy of the old wire. -/
theorem query {x : Nat → Bool} {src : Fin w → Nat} {cs : List (Fin w × Fin w)} {s}
    (h : bRun x (compile src cs) = some s) (t : Nat) (i : Fin w) :
    s.out (port (cs.take t) i) = some (run (fun j => x (src j)) (cs.take t) i) := by
  obtain ⟨u, hu, hm⟩ := simulate x src (cs.take t)
  obtain ⟨gs, hg⟩ := compile_prefix src (cs.take t) (cs.drop t)
  rw [List.take_append_drop] at hg
  rw [hg] at h
  exact (bRun_history hu h (hm.bound i)).trans (hm.value i)

theorem all_queries (x : Nat → Bool) (src : Fin w → Nat) (cs : List (Fin w × Fin w)) :
    ∃ s, bRun x (compile src cs) = some s ∧ s.time = w + count cs ∧
      ∀ t i, s.out (port (cs.take t) i) = some (run (fun j => x (src j)) (cs.take t) i) := by
  obtain ⟨s, hs, hm⟩ := simulate x src cs
  exact ⟨s, hs, hm.time, query hs⟩

#print axioms compile_length
#print axioms compile_count
#print axioms count_le_length
#print axioms bounds
#print axioms port_iff
#print axioms Matches.snoc
#print axioms correct
#print axioms query
#print axioms all_queries

end CCV.Model.Named
