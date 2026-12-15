import CCV.Generator.Code

namespace CCV.Generator.Dispatch

open CCV.Replay

/-- A bounded symbol on the main stack. Use a delimiter so that the word
    underneath is completely unrestricted. -/
def mark (j : Nat) (a : List Bool) := List.replicate j true ++ false :: a

@[simp] theorem length_mark (j : Nat) (a : List Bool) :
    (mark j a).length = j + (a.length + 1) := by simp [mark]

theorem mark_succ (j : Nat) (a : List Bool) : mark (j+1) a = true :: mark j a := by
  rw [mark, mark, List.replicate_succ, List.cons_append]

def push (x : Bool) : Cmd := .act fun _ => ⟨.stay, .push x, .keep⟩

def put : Nat → Cmd
  | 0 => push false
  | j+1 => .seq (put j) (push true)

def pop : Cmd := .act fun _ => ⟨.stay, .pop, .keep⟩

def more (v : View) : Bool := v.main == some true

/-- Finite unrolling: the functions generating the leaves are evaluated
    only at the constants `0,...,bound`, not on run-time naturals. -/
def select : Nat → (Nat → Cmd) → Cmd
  | 0, k => .seq pop (k 0)
  | n+1, k => .branch more (.seq pop (select n (fun j => k (j+1)))) (.seq pop (k 0))

def finish : Nat → (Nat → Prog) → Prog
  | 0, k => .pre pop (k 0)
  | n+1, k => .branch more (.pre pop (finish n (fun j => k (j+1)))) (.pre pop (k 0))

variable {p r a b : List Bool} {q : Option Bool} {S n j : Nat} {t : Store}
  {tag : Tag} {out : List Bool}

theorem put_exec (hs : a.length + b.length + j + 1 ≤ S) :
    Exec p q S (put j) ⟨r, a, b⟩ ⟨r, mark j a, b⟩ := by
  have he : (mark j a).length + b.length ≤ S := by rw [length_mark]; omega
  induction j with
  | zero => exact .act (show a.length + b.length ≤ S by omega) he
  | succ j ih =>
    rw [mark_succ] at he ⊢
    have h := ih (by omega) (by rw [length_mark]; omega)
    exact .seq h (.act h.end_le he)

private theorem pop_exec {x : Bool} (hs : a.length + b.length + 1 ≤ S) :
    Exec p q S pop ⟨r, x :: a, b⟩ ⟨r, a, b⟩ :=
  .act (show (x :: a).length + b.length ≤ S by rw [List.length_cons]; omega)
    (show a.length + b.length ≤ S by omega)

theorem select_exec {k : Nat → Cmd} (hj : j ≤ n) (hs : a.length + b.length + j + 1 ≤ S)
    (hk : Exec p q S (k j) ⟨r, a, b⟩ t) : Exec p q S (select n k) ⟨r, mark j a, b⟩ t := by
  induction n generalizing j k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact .seq (pop_exec hs) hk
  | succ n ih =>
    cases j with
    | zero => exact .no rfl (.seq (pop_exec hs) hk)
    | succ j =>
      rw [mark_succ]
      refine .yes rfl (.seq (pop_exec ?_) (ih (k := fun i => k (i+1)) (j := j)
        (by omega) (by omega) hk))
      rw [length_mark]; omega

theorem finish_done {k : Nat → Prog} (hj : j ≤ n) (hs : a.length + b.length + j + 1 ≤ S)
    (hk : Done p q S (k j) ⟨r, a, b⟩ tag out) :
    Done p q S (finish n k) ⟨r, mark j a, b⟩ tag out := by
  induction n generalizing j k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact .pre (pop_exec hs) hk
  | succ n ih =>
    cases j with
    | zero => exact .no rfl (.pre (pop_exec hs) hk)
    | succ j =>
      rw [mark_succ]
      refine .yes rfl (.pre (pop_exec ?_) (ih (k := fun i => k (i+1)) (j := j)
        (by omega) (by omega) hk))
      rw [length_mark]; omega

#print axioms select_exec
#print axioms finish_done

end CCV.Generator.Dispatch
