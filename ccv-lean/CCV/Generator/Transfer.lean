import CCV.Generator.Multiply

namespace CCV.Generator.Transfer

open CCV.Replay

/- Insert a bit at the *bottom* of aux, preserving an arbitrary main
   suffix. The temporary stack consists of pairs `false,bit` followed
   by a `true` delimiter. -/
private def save : Cmd :=
  .loop (fun v => v.aux.isSome)
    (.seq (.act fun v => ⟨.stay, .push (v.aux.getD false), .pop⟩) (Dispatch.push false))

private def load : Cmd :=
  .loop (fun v => v.main == some false)
    (.seq Dispatch.pop (.act fun v => ⟨.stay, .pop, .push (v.main.getD false)⟩))

private def insert (b : Bool) : Cmd := .seq save
  (.seq (.act fun _ => ⟨.stay, .keep, .push b⟩) load)

private def bottom (b : Bool) : Cmd :=
  .seq Dispatch.pop (.seq (Dispatch.push true) (.seq (insert b) Dispatch.pop))

def move : Cmd := .loop (fun v => v.main.isSome)
  (.branch (fun v => v.main.getD false) (bottom true) (bottom false))

variable {p r : List Bool} {q : Option Bool} {S : Nat}

private theorem insert_exec (b : Bool) (a x : List Bool)
    (hs : a.length + 2*x.length + 2 ≤ S) :
    Exec p q S (insert b) ⟨r, true :: a, x⟩ ⟨r, true :: a, x ++ [b]⟩ := by
  suffices ∀ u : List Bool, u.length + 2*x.length + 1 ≤ S → ∀ {y : List Bool},
      Exec p q S load ⟨r, u, x ++ [b]⟩ ⟨r, true :: a, y⟩ →
      Exec p q S (insert b) ⟨r, u, x⟩ ⟨r, true :: a, y⟩ by
    exact this (true :: a) (by simp; omega) (.stop rfl (by simp [Store.cost]; omega))
  clear hs
  induction x with
  | nil =>
    intro u h y tail
    exact .seq (.stop rfl (by simp [Store.cost] at *; omega))
      (.seq (.act (by simp [Store.cost] at *; omega) tail.start_le) tail)
  | cons c x ih =>
    intro u h y tail
    rw [List.length_cons] at h
    have saveStep : Exec p q S (.seq (.act fun v => ⟨.stay, .push (v.aux.getD false), .pop⟩)
        (Dispatch.push false)) ⟨r, u, c :: x⟩ ⟨r, false :: c :: u, x⟩ := by
      have hc : (c :: u).length + x.length ≤ S := by simp; omega
      exact .seq (.act (by simp [Store.cost]; omega) hc)
        (.act hc (show (false :: c :: u).length + x.length ≤ S by simp; omega))
    have loadStep : Exec p q S load ⟨r, false :: c :: u, x ++ [b]⟩ ⟨r, true :: a, y⟩ := by
      have hc : (c :: u).length + (x ++ [b]).length ≤ S := by simp; omega
      exact .more rfl (.seq (.act (by simp [Store.cost]; omega) hc) (.act hc tail.start_le)) tail
    cases ih (false :: c :: u) (by simp; omega) loadStep with
    | seq before after => exact .seq (.more rfl saveStep before) after

private theorem bottom_exec (b : Bool) (a x : List Bool)
    (hs : a.length + 2*x.length + 2 ≤ S) :
    Exec p q S (bottom b) ⟨r, b :: a, x⟩ ⟨r, a, x ++ [b]⟩ := by
  have h := insert_exec (p := p) (q := q) (r := r) b a x hs
  have ha : a.length + x.length ≤ S := by omega
  exact .seq (.act (by simp [Store.cost]; omega) ha) (.seq (.act ha h.start_le)
    (.seq h (.act h.end_le (show a.length + (x ++ [b]).length ≤ S by simp; omega))))

/-- Transfer in original order, in contrast to a single stack reversal. -/
theorem move_exec (a x : List Bool) (hs : 2*(a.length + x.length) ≤ S) :
    Exec p q S move ⟨r, a, x⟩ ⟨r, [], x ++ a⟩ := by
  induction a generalizing x with
  | nil => rw [List.append_nil]; exact .stop rfl (by simp [Store.cost] at *; omega)
  | cons c a ih =>
    rw [List.length_cons] at hs
    have h := bottom_exec (p := p) (q := q) (r := r) (S := S) c a x (by omega)
    have tail := ih (x ++ [c]) (by simp; omega)
    rw [List.append_assoc, List.singleton_append] at tail
    refine .more rfl ?_ tail
    cases c
    · exact .no rfl h
    · exact .yes rfl h

theorem unload_exec (a : List Bool) (hs : 2*a.length ≤ S) :
    Exec p q S move.swap ⟨r, [], a⟩ ⟨r, a, []⟩ :=
  (move_exec (p := p) (q := q) (r := r) (S := S) a [] hs).swap

#print axioms move_exec
#print axioms unload_exec

end CCV.Generator.Transfer
