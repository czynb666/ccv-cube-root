import CCV.Generator.ParamLoop

namespace CCV.Generator.Param
open CCV.Replay

variable {p : List Bool} {q : Option Bool} {S : Nat}

/-- A nonzero high part is witnessed by the first remaining one, even if
    the tape has redundant zeroes after it. -/
def firstOne : Cmd :=
  .loop (fun v => v.param == some false) (.act fun _ => ⟨.next, .keep, .keep⟩)

theorem firstOne_exec (d a b : List Bool) (hb : a.length + b.length ≤ S) :
    ∃ t : List Bool, Exec p q S firstOne ⟨d, a, b⟩ ⟨t, a, b⟩ ∧
      t.head?.isSome = decide (0 < num d) := by
  induction d with
  | nil => exact ⟨[], .stop rfl hb, rfl⟩
  | cons x d ih =>
    cases x with
    | false =>
      obtain ⟨t, ht, e⟩ := ih
      refine ⟨t, .more rfl (.act hb hb) ht, ?_⟩
      rw [e, num_cons, Bool.toNat_false, Nat.zero_add]
      cases num d <;> rfl
    | true =>
      refine ⟨true :: d, .stop rfl hb, ?_⟩
      rw [num_cons, Bool.toNat_true, decide_eq_true (by omega : 0 < 1 + 2 * num d)]
      rfl

namespace Ripple

/-- `f` combines the outgoing state with nonzeroness of the unread suffix. -/
def test (r : Ripple) (c : Bool) (f : Bool → Bool → Bool) (a d : List Bool) : Bool :=
  f (r.flag c a d) (decide (0 < num (d.drop a.length)))

private def arm (k : Cmd) : Cmd := .seq restoreRewind (.seq k (Unary.collect id))

/-- Dispatch before exiting the ripple loop. Put the selected arm's output
    back on the scratch stack so that the enclosing loop sees empty `main`.
    The final restore recovers it without needing a separate flag cell. -/
def branch (r : Ripple) (c : Bool) (f : Bool → Bool → Bool) (k : Bool → Cmd) : Cmd :=
  .seq (r.forward c fun b => .seq firstOne
    (.branch (fun v => f b v.param.isSome) (arm (k true)) (arm (k false)))) Unary.restore

private theorem arm_exec (t : List Bool) {k : Cmd} {a d z : List Bool}
    (h : Exec p q S k ⟨p, a, []⟩ ⟨d, z, []⟩) :
    Exec p q S (arm k) ⟨t, [], a.reverse⟩ ⟨d, [], z.reverse⟩ :=
  .seq (restoreRewind_exec _ _ h.start_le) (.seq h (Unary.exec_reverse _ h.end_le))

theorem branch_exec (r : Ripple) (c : Bool) (f : Bool → Bool → Bool) (k : Bool → Cmd)
    (a d : List Bool) {u z : List Bool}
    (h : Exec p q S (k (r.test c f a d)) ⟨p, r.bits c a d, []⟩ ⟨u, z, []⟩) :
    Exec p q S (r.branch c f k) ⟨d, a, []⟩ ⟨u, z, []⟩ := by
  have hs : a.length ≤ S := by simpa [Store.cost] using h.start_le
  have back := Unary.exec_restore_reverse (p := p) (q := q) (S := S) (r := u) [] z
    (by simpa [Store.cost] using h.end_le)
  rw [List.append_nil] at back
  refine .seq (r.forward_exec c _ a [] d hs rfl ?_) back
  rw [List.append_nil]
  obtain ⟨t, ht, e⟩ := firstOne_exec (p := p) (q := q) (S := S) (d.drop a.length) []
    (r.bits c a d).reverse (by simpa)
  refine .seq ht ?_
  unfold test at h
  rw [← e] at h
  cases he : f (r.flag c a d) t.head?.isSome <;> rw [he] at h
  · exact .no he (arm_exec t h)
  · exact .yes he (arm_exec t h)

private def push (b : Bool) : Cmd := .act fun _ => ⟨.stay, .push b, .keep⟩

/-- When the caller needs to retain the flag, expose it as the only aux bit. -/
def stamped (r : Ripple) (c : Bool) (f : Bool → Bool → Bool) : Cmd :=
  .seq (r.branch c f push) (.act fun v => ⟨.stay, .pop, .push (v.main.getD false)⟩)

theorem stamped_exec (r : Ripple) (c : Bool) (f : Bool → Bool → Bool) (a d : List Bool)
    (hs : a.length + 1 ≤ S) :
    Exec p q S (r.stamped c f) ⟨d, a, []⟩ ⟨p, r.bits c a d, [r.test c f a d]⟩ := by
  have h : (r.bits c a d).length + 1 ≤ S := by simpa
  have add : Exec p q S (push (r.test c f a d)) ⟨p, r.bits c a d, []⟩
      ⟨p, r.test c f a d :: r.bits c a d, []⟩ := .act (Nat.le_of_succ_le h) h
  exact .seq (r.branch_exec c f push a d add) (.act h h)

theorem stamped_iff (r : Ripple) (c : Bool) (f : Bool → Bool → Bool) (a d : List Bool) :
    Exec p q S (r.stamped c f) ⟨d, a, []⟩ ⟨p, r.bits c a d, [r.test c f a d]⟩ ↔
      a.length + 1 ≤ S := by
  exact ⟨fun h => by simpa [Store.cost] using h.end_le, r.stamped_exec c f a d⟩

private def pop : Cmd := .act fun _ => ⟨.stay, .keep, .pop⟩

/-- `Prog` branches may return different tags. Consume the temporary flag
    before entering either program, restoring both stacks to the ABI. -/
def dispatch (r : Ripple) (c : Bool) (f : Bool → Bool → Bool) (k : Bool → Prog) : Prog :=
  .pre (r.stamped c f)
    (.branch (fun v => v.aux.getD false) (.pre pop (k true)) (.pre pop (k false)))

theorem dispatch_done (r : Ripple) (c : Bool) (f : Bool → Bool → Bool) (k : Bool → Prog)
    (a d : List Bool) {tag : Tag} {out : List Bool} (hs : a.length + 1 ≤ S)
    (h : Done p q S (k (r.test c f a d)) ⟨p, r.bits c a d, []⟩ tag out) :
    Done p q S (r.dispatch c f k) ⟨d, a, []⟩ tag out := by
  refine .pre (r.stamped_exec c f a d hs) ?_
  have hb : (r.bits c a d).length + 1 ≤ S := by simpa
  cases he : r.test c f a d <;> rw [he] at h
  · exact .no rfl (.pre (.act hb (Nat.le_of_succ_le hb)) h)
  · exact .yes rfl (.pre (.act hb (Nat.le_of_succ_le hb)) h)

#print axioms firstOne_exec
#print axioms branch_exec
#print axioms stamped_iff
#print axioms dispatch_done

end Ripple

end CCV.Generator.Param
