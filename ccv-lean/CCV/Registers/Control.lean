import CCV.Generator.Code

namespace CCV.Registers.Control

open CCV.Generator CCV.Replay

def pop : Cmd := .act fun _ => ⟨.stay, .keep, .pop⟩

def bit (v : View) := v.aux.getD false

def choose (cmp a b : Cmd) : Cmd := .seq cmp (.branch bit (.seq pop a) (.seq pop b))

def dispatch (cmp : Cmd) (a b : Prog) : Prog := .pre cmp (.branch bit (.pre pop a) (.pre pop b))

/-- Compare once on entry, and once after each execution of the body. -/
def repeatWhile (cmp a : Cmd) : Cmd :=
  .seq cmp (.seq (.loop bit (.seq pop (.seq a cmp))) pop)

variable {p z : List Bool} {q : Option Bool} {S : Nat} {s t u : Store} {f : Bool}
  {a b cmp : Cmd} {l r : Prog} {tag : Tag} {out : List Bool}

theorem pop_exec (h : (Store.mk p z [f]).cost ≤ S) :
    Exec p q S pop ⟨p, z, [f]⟩ ⟨p, z, []⟩ :=
  .act h (Nat.le_of_succ_le h)

theorem choose_yes (h : Exec p q S cmp s ⟨p, z, [true]⟩) (k : Exec p q S a ⟨p, z, []⟩ t) :
    Exec p q S (choose cmp a b) s t := .seq h (.yes rfl (.seq (pop_exec h.end_le) k))

theorem choose_no (h : Exec p q S cmp s ⟨p, z, [false]⟩) (k : Exec p q S b ⟨p, z, []⟩ t) :
    Exec p q S (choose cmp a b) s t := .seq h (.no rfl (.seq (pop_exec h.end_le) k))

theorem dispatch_yes (h : Exec p q S cmp s ⟨p, z, [true]⟩)
    (k : Done p q S l ⟨p, z, []⟩ tag out) : Done p q S (dispatch cmp l r) s tag out :=
  .pre h (.yes rfl (.pre (pop_exec h.end_le) k))

theorem dispatch_no (h : Exec p q S cmp s ⟨p, z, [false]⟩)
    (k : Done p q S r ⟨p, z, []⟩ tag out) : Done p q S (dispatch cmp l r) s tag out :=
  .pre h (.no rfl (.pre (pop_exec h.end_le) k))

theorem stop (h : Exec p q S cmp s ⟨p, z, [false]⟩) :
    Exec p q S (repeatWhile cmp a) s ⟨p, z, []⟩ :=
  .seq h (.seq (.stop rfl h.end_le) (pop_exec h.end_le))

theorem more (h : Exec p q S cmp s ⟨p, z, [true]⟩) (k : Exec p q S a ⟨p, z, []⟩ t)
    (tail : Exec p q S (repeatWhile cmp a) t u) : Exec p q S (repeatWhile cmp a) s u := by
  cases tail with
  | seq check rest =>
    cases rest with
    | seq loop finish => exact .seq h (.seq (.more rfl (.seq (pop_exec h.end_le)
        (.seq k check)) loop) finish)

#print axioms stop
#print axioms more

end CCV.Registers.Control
