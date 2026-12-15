import CCV.Generator.UnaryCore
import CCV.Generator.ParamBits

namespace CCV.Generator.Param
open CCV.Replay

variable {p : List Bool} {q : Option Bool} {S : Nat}

namespace Ripple

private def live (v : View) := v.main.isSome

private def advance (r : Ripple) (c : Bool) (v : View) : Bool :=
  r.next c (v.main.getD false) (v.param.getD false)

private def tick (r : Ripple) (c : Bool) : Cmd :=
  .act fun v => ⟨.next, .pop, .push (r.emit c (v.main.getD false) (v.param.getD false))⟩

private def checkEnd (k : Bool → Cmd) : Cmd := .branch live .skip (k false)

/-- A state-one run consumes all bits keeping state one and then, if
    present, the single bit clearing it. No flag cell is used here. -/
private def propagate (r : Ripple) (k : Bool → Cmd) : Cmd :=
  .seq (.loop (fun v => live v && r.advance true v) (r.tick true))
    (.branch live (.seq (r.tick true) (checkEnd k)) (k true))

private def outer (r : Ripple) (k : Bool → Cmd) : Cmd :=
  .loop live (.branch (r.advance false)
    (.seq (r.tick false) (r.propagate k)) (.seq (r.tick false) (checkEnd k)))

/-- The control location carries the state. `k` runs once on a drained
    main stack, seeing the final state and the unread parameter suffix. -/
def forward (r : Ripple) (c : Bool) (k : Bool → Cmd) : Cmd :=
  .seq (if c then r.propagate k else checkEnd k) (r.outer k)

private theorem drop_tail (d : List Bool) (n : Nat) : d.drop (n+1) = d.tail.drop n := by
  cases d <;> simp

/-- The reversed output sits above any old scratch prefix; the continuation
    must leave the main stack empty so the enclosing loop exits. -/
theorem forward_exec (r : Ripple) (c : Bool) (k : Bool → Cmd) (a b d : List Bool)
    {t : Store} (hs : a.length + b.length ≤ S) (ht : t.main = [])
    (hk : Exec p q S (k (r.flag c a d))
      ⟨d.drop a.length, [], (r.bits c a d).reverse ++ b⟩ t) :
    Exec p q S (r.forward c k) ⟨d, a, b⟩ t := by
  induction a generalizing c b d with
  | nil =>
    have done : Exec p q S (r.outer k) t t :=
      .stop (by simp [live, Store.view, ht]) hk.end_le
    cases c with
    | false => exact .seq (.no rfl hk) done
    | true => exact .seq (.seq (.stop rfl hs) (.no rfl hk)) done
  | cons x a ih =>
    let y := r.emit c x (digit d)
    have hb : a.length + (y :: b).length ≤ S := by
      simp only [List.length_cons] at hs ⊢; omega
    have step : Exec p q S (r.tick c) ⟨d, x :: a, b⟩ ⟨d.tail, a, y :: b⟩ := .act hs hb
    rw [flag, bits, List.length_cons, drop_tail, List.reverse_cons, List.append_assoc,
      List.singleton_append] at hk
    have h := ih (r.next c x (digit d)) (y :: b) d.tail hb hk
    cases c with
    | false =>
      cases e : r.next false x (digit d) <;> rw [e] at h
      · cases h with
        | seq h₁ h₂ => exact .seq (.yes rfl (.skip hs)) (.more rfl (.no e (.seq step h₁)) h₂)
      · cases h with
        | seq h₁ h₂ => exact .seq (.yes rfl (.skip hs)) (.more rfl (.yes e (.seq step h₁)) h₂)
    | true =>
      cases e : r.next true x (digit d) <;> rw [e] at h
      · cases h with
        | seq h₁ h₂ => exact .seq (.seq (.stop e hs) (.yes rfl (.seq step h₁))) h₂
      · cases h with
        | seq h₁ h₂ =>
          cases h₁ with
          | seq loop exit => exact .seq (.seq (.more e step loop) exit) h₂

end Ripple

def rewind : Cmd := .act fun _ => ⟨.rewind, .keep, .keep⟩

theorem rewind_exec (d a b : List Bool) (hs : a.length + b.length ≤ S) :
    Exec p q S rewind ⟨d, a, b⟩ ⟨p, a, b⟩ := .act hs hs

def restoreRewind : Cmd := .seq Unary.restore rewind

theorem restoreRewind_exec (d a : List Bool) (hs : a.length ≤ S) :
    Exec p q S restoreRewind ⟨d, [], a.reverse⟩ ⟨p, a, []⟩ := by
  have h := Unary.exec_restore (p := p) (q := q) (S := S) (r := d) [] a.reverse (by simpa)
  rw [List.reverse_reverse, List.append_nil] at h
  exact .seq h (rewind_exec _ _ _ h.end_le)

namespace Ripple

/-- Read from the current head, replace the main word, then rewind. -/
def write (r : Ripple) (c : Bool) : Cmd := .seq (r.forward c (fun _ => .skip)) restoreRewind

theorem write_exec (r : Ripple) (c : Bool) (a d : List Bool) (hs : a.length ≤ S) :
    Exec p q S (r.write c) ⟨d, a, []⟩ ⟨p, r.bits c a d, []⟩ := by
  have h := restoreRewind_exec (p := p) (q := q) (S := S) (d.drop a.length)
    (r.bits c a d) (by simpa)
  refine .seq (r.forward_exec c _ a [] d hs rfl ?_) h
  rw [List.append_nil]
  exact .skip h.start_le

theorem write_iff (r : Ripple) (c : Bool) (a d : List Bool) :
    Exec p q S (r.write c) ⟨d, a, []⟩ ⟨p, r.bits c a d, []⟩ ↔ a.length ≤ S :=
  ⟨fun h => h.start_le, r.write_exec c a d⟩

#print axioms forward_exec
#print axioms write_exec
#print axioms write_iff

end Ripple

end CCV.Generator.Param
