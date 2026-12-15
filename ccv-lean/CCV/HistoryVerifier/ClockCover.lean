import CCV.Replay.Uniform

namespace CCV.HistoryVerifier.Clock
open CCV.Replay

/-- One extra high bit above the product bound on active configurations. -/
def width (g : Gen) (params : List Bool) (U : Nat) : Nat :=
  sizeBits g.states + (sizeBits params.length + ((U + 1) + (U + 1))) + 1

theorem width_eq (g : Gen) (params : List Bool) (U : Nat) :
    width g params U = 2 * U + sizeBits params.length + sizeBits g.states + 3 := by
  unfold width; omega

variable {g : Gen} {params addr : List Bool} {U n : Nat} {c t : g.Cfg}

private theorem suffix_mem {p r : List Bool} (h : ∃ seen, p = seen ++ r) :
    r ∈ Cover.suffixes p := by
  obtain ⟨seen, rfl⟩ := h
  induction seen with
  | nil => exact Cover.mem_suffixes _
  | cons _ _ ih => exact .tail _ ih

private theorem suffix_count (p : List Bool) : (Cover.suffixes p).length = p.length + 1 := by
  induction p <;> simp_all [Cover.suffixes]

private theorem stack_count (u : Nat) :
    (Cover.stacks [false, true] u).length + 1 = 2 ^ (u + 1) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [Nat.pow_succ, ← ih, Cover.stacks]
    simp only [List.flatMap_cons, List.flatMap_nil, List.length_cons, List.length_append,
      List.length_map, List.length_nil]
    omega

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (b : Nat)
    (h : ∀ x, (f x).length = b) : (xs.flatMap f).length = xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, h, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm b]

/-- This list is never constructed by the simulation. Only the fixed `params`
    is shared; the moving input head has `params.length + 1` positions. -/
private def active (g : Gen) (params : List Bool) (U : Nat) : List g.Cfg :=
  let xs := Cover.stacks [false, true] U
  (List.finRange g.states).flatMap fun pc => (Cover.suffixes params).flatMap fun r =>
    xs.flatMap fun a => xs.map fun b => .active params r none pc a b

private theorem active_count (g : Gen) (params : List Bool) (U : Nat) :
    (active g params U).length ≤
      2 ^ (sizeBits g.states + (sizeBits params.length + ((U + 1) + (U + 1)))) := by
  let xs := Cover.stacks [false, true] U
  have he : (active g params U).length =
      g.states * ((params.length + 1) * (xs.length * xs.length)) := by
    unfold active
    rw [flat_length _ _ ((params.length + 1) * (xs.length * xs.length)), List.length_finRange]
    intro pc
    rw [flat_length _ _ (xs.length * xs.length), suffix_count]
    intro r
    exact flat_length _ _ _ (fun _ => List.length_map _)
  have hx : xs.length ≤ 2 ^ (U + 1) := Nat.le_of_lt (Nat.le_of_eq (stack_count U))
  have hp : params.length + 2 < 2 ^ sizeBits params.length := Nat.lt_log2_self
  have hg : g.states + 2 < 2 ^ sizeBits g.states := Nat.lt_log2_self
  rw [he, Nat.pow_add, Nat.pow_add, Nat.pow_add]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul hx hx))

private theorem mem_cover (hr : g.ReadOnly params none c) (hc : g.cost c ≤ U)
    (stop : g.step c = none → c = t) : c ∈ t :: active g params U := by
  cases c with
  | stopped tag out => exact List.mem_cons.mpr (.inl (stop rfl))
  | active p r q pc a b =>
    obtain ⟨rfl, rfl, hs⟩ := hr
    have full (v : Bool) : v ∈ [false, true] := by cases v <;> decide
    change a.length + b.length ≤ U at hc
    apply List.mem_cons_of_mem
    simp only [active, List.mem_flatMap, List.mem_map]
    exact ⟨pc, List.mem_finRange pc, r, suffix_mem hs, a, Cover.mem_stacks full (by omega),
      b, Cover.mem_stacks full (by omega), rfl⟩

/-- Determinism excludes repeats before a first halt. The sole possible
    stopped state on this trajectory is `t`, irrespective of the output format. -/
theorem terminal_lt (h : Run.iter g.step (g.start params none addr) n = some t)
    (ht : g.step t = none) (hb : Run.peak g.step g.cost (g.start params none addr) n ≤ U) :
    n < 2 ^ width g params U := by
  have hc : n < (t :: active g params U).length := by
    apply Run.terminal_lt_length h ht
    intro i a hi
    have hp := Nat.le_trans (Run.le_peak (Run.iter_le_terminal h ht hi) hi) hb
    have ha := (g.readOnly_start params none addr).run (Run.of_iter hi
      (b := U) (by
        apply Run.peak_le_iff.mpr
        intro j hj b hjb
        exact Nat.le_trans (Run.le_peak (Nat.le_trans hj (Run.iter_le_terminal h ht hi)) hjb) hb))
    exact mem_cover ha hp fun he => (Run.iter_terminal_unique hi h he ht).2
  rw [List.length_cons] at hc
  have le := active_count g params U
  rw [width, Nat.pow_succ]
  have pos := Nat.two_pow_pos (sizeBits g.states + (sizeBits params.length + ((U+1)+(U+1))))
  omega

theorem cutoff (r : Run g.step g.cost U (g.start params none addr) t) (ht : g.step t = none) :
    ∃ i, i ≤ 2 ^ width g params U - 1 ∧
      Run.iter g.step (g.start params none addr) i = some t ∧
      Run.peak g.step g.cost (g.start params none addr) i ≤ U := by
  obtain ⟨i, hi, hs⟩ := r.to_iter
  have := terminal_lt hi ht hs
  exact ⟨i, by omega, hi, hs⟩

#print axioms terminal_lt
#print axioms cutoff

end CCV.HistoryVerifier.Clock
