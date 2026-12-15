import CCV.SeedCursor.Cells
import CCV.IndexExpr.Syntax
import CCV.Encoding.ExtraRow

namespace CCV.SeedCursor
open Registers IndexExpr Encoding.Extra.Mixed

variable {v n : Nat}

private def lookup : List Nat → Expr v → Expr v
  | [], _ => 0
  | a :: l, j => .iteLt j 1 (.lit a) (lookup l (j-1))

private theorem eval_lookup (l : List Nat) (j : Expr v) (z : Nat) (x : Bank v) :
    (lookup l j).eval z x = (l[j.eval z x]?).getD 0 := by
  induction l generalizing j with
  | nil => simp only [List.getElem?_nil]; rfl
  | cons a l ih =>
    rw [lookup, Expr.eval, ih]
    change (if j.eval z x < 1 then a else (l[j.eval z x - 1]?).getD 0) = _
    cases j.eval z x with
    | zero => rfl
    | succ k => rw [ite_eq_right (by omega)]; rfl

private def atKey (g : Model.Gate 1) (j : Expr v) := lookup ((rows g).map Cell.key) j

private theorem eval_atKey (g : Model.Gate 1) (j : Expr v) (z : Nat) (x : Bank v) :
    (atKey g j).eval z x = (((rows g).map Cell.key)[j.eval z x]?).getD 0 :=
  eval_lookup _ _ _ _

/-- The constructor fixes the postorder shape. Only pack coordinates need
    the actual labels, not the representatives used for the shape lookup. -/
def rowKey (N t a b j : Expr v) : Expr v :=
  let seed := atKey (.input 0) j
  let cmp := atKey (.cmp 0 0) j
  let pack : Expr v := .iteLt a N (.iteLt b N (atKey (.pack 0 0 0 0) j) 0) 0
  let splitKey : Expr v := .iteLt a N (atKey (.split 0 0) j) 0
  .iteLt t 8
    (.iteLt t 4 (.iteLt t 1 0 seed) (.iteLt t 6 0 (.iteLt t 7 (atKey (.neg 0) j) cmp)))
    (.iteLt t 13
      (.iteLt t 11 (.iteLt t 10 seed (.iteLt a N seed 0))
        (.iteLt t 12 (atKey (.dual 0) j) (atKey (.perm id 0) j)))
      (.iteLt t 15 (.iteLt t 14 cmp pack) (.iteLt t 16 splitKey 0)))

def record (n t p q a b : Nat) : Record n := { tag := t, p, q, a, b }

def selected (r : Record n) (j : Nat) := (rows (r.parse.getD .pad))[j]?

theorem Cell.key_pos (u : Cell n) : 0 < u.key := by
  cases u <;> simp only [key] <;> omega

theorem eval_rowKey (N t a b j : Expr v) (z : Nat) (x : Bank v) (p q : Nat)
    (hn : 0 < N.eval z x) :
    (rowKey N t a b j).eval z x =
      ((selected (record (N.eval z x) (t.eval z x) p q (a.eval z x) (b.eval z x))
        (j.eval z x)).map Cell.key).getD 0 := by
  simp only [rowKey, Expr.eval, eval_atKey, selected, ← List.getElem?_map]
  generalize N.eval z x = n at *
  generalize t.eval z x = tag
  generalize a.eval z x = i
  generalize b.eval z x = k
  generalize j.eval z x = r
  have hr : ∀ u, (record n 12 p q i k).images u < n := fun _ => hn
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 11 | 13 => rfl
  | 10 | 14 | 15 =>
    simp only [Record.parse, record]
    by_cases hi : i < n <;> by_cases hk : k < n <;>
      simp [hi, hk, -List.getElem?_map] <;> rfl
  | 12 => rw [Record.parse, dite_eq_left hr]; rfl
  | u+16 =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    rfl

theorem selected_labels {r : Record n} {j : Nat} {u : Cell n} (h : selected r j = some u) :
    u.Labels r.a r.b := by
  have hm := List.mem_of_getElem? h
  change u ∈ rows (r.parse.getD .pad) at hm
  rw [Record.parse] at hm
  split at hm <;> repeat' split at hm
  all_goals simp only [Option.getD_some, Option.getD_none, rows, outRows, rawRows,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  all_goals rcases hm with (_ | _) <;> first | subst u; exact True.intro | skip
  all_goals grind [Cell.Labels]

#print axioms eval_rowKey
#print axioms selected_labels

end CCV.SeedCursor
