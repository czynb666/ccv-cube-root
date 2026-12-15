import CCV.BuildCursor.Core
import CCV.Generator.Relocate
import CCV.MixedOut.Decode
import CCV.TransCursor.Base

namespace CCV.OutCursor.Decode
open BuildCursor IndexExpr MixedSchedule RowCursor
open Generator.Template (rename)
open Sharing (Bus patches)

variable {m : Nat}

-- Local names for the private numbering and row syntax of `MixedOut.decodeB`.
def pins (s t : Nat) (r : Readout.Tests m Nat) : Bus
  | 0 => s
  | 1 => t
  | 2 => r.bit
  | j+3 => if h : j < m then r.p ⟨j,h⟩ else if h : j-m < m then r.q ⟨j-m,h⟩ else s

private def anyFin (f : Fin m → Words.Expr) : Words.Expr :=
  Encoding.anyTree m (fun j => if h : j < m then f ⟨j,h⟩ else .lit false)

private def pVar (j : Fin m) : Words.Expr := .var (j.val + 3)
private def qVar (j : Fin m) : Words.Expr := .var (m + j.val + 3)

private def first (j : Fin m) : Words.Expr :=
  .and (qVar j) (.not (anyFin (fun k : Fin m => if k.val < j.val then qVar k else .lit false)))

private def plane : Words.Expr := .and (.not (.var 0)) (.var 1)

def body (m : Nat) : Nat → Words.Expr
  | 0 => .not (.or (.var 0) (.var 1))
  | 1 => .var 0
  | 2 => plane
  | 3 => .and (.var 0) (.var 2)
  | 4 => .and (.var 0) (.not (.var 2))
  | 5 => .and plane (anyFin (fun j : Fin m => .and (first j) (pVar j)))
  | 6 => .and plane (.not (anyFin (qVar (m := m))))
  | j+7 => if h : j < m then .and plane (.and (first ⟨j,h⟩) (.not (pVar ⟨j,h⟩))) else .lit false

theorem gate (s t : Nat) (r : Readout.Tests m Nat) (b j : Nat) (hj : j < MixedOut.rowN m) :
    (MixedOut.decodeB s t r b).gate j =
      (patches (m+7) (MixedOut.rowH m) (body m) (pins s t r) b).gate j := by
  unfold MixedOut.decodeB Sharing.seqB
  dsimp only
  split
  · with_unfolding_all rfl
  · exact False.elim (‹¬ _› hj)

private theorem any_rename (a : Bus) {f g : Nat → Words.Expr}
    (hf : ∀ j, j < m → f j = rename a (g j)) :
    Encoding.anyTree m f = rename a (Encoding.anyTree m g) := by
  change TreeCursor.Fold.tree false m f = rename a (TreeCursor.Fold.tree false m g)
  induction m using Nat.strongRecOn generalizing f g with
  | ind m ih =>
    rcases show m = 0 ∨ m = 1 ∨ 1 < m by omega with rfl | rfl | hm
    · rw [TreeCursor.Fold.tree_zero, TreeCursor.Fold.tree_zero]; rfl
    · rw [TreeCursor.Fold.tree_one, TreeCursor.Fold.tree_one]; exact hf 0 (by decide)
    rw [TreeCursor.Fold.tree_split false f hm, TreeCursor.Fold.tree_split false g hm]
    simp only [Bool.false_eq_true, ite_false, rename]
    refine congr (congrArg Words.Expr.or ?_) ?_
    · exact ih (m/2) (by omega) (fun j hj => hf j (by omega))
    · exact ih (m-m/2) (by omega) (fun j hj => hf (m/2+j) (by omega))

private theorem eval_anyFin {v z : Nat} {x : Registers.Bank v} {n : Expr v} {u : Term (v+1)}
    {a : Bus} {f : Fin m → Words.Expr} (hn : n.eval z x = m)
    (hu : ∀ j : Fin m, u.eval z (push j.val x) = rename a (f j)) :
    (Term.any n u).eval z x = rename a (anyFin f) := by
  rw [Term.eval_any, hn, anyFin]
  apply any_rename
  intro j hj
  rw [dite_eq_left hj]
  exact hu ⟨j,hj⟩

-- The inner tree scans all indices but only tests those below the outer index.
private def winner (n : E) (qs : Wire) : Term 2 :=
  .and (.var qs) (.not (.any n.wk
    (.iteLt (.var 0) (.var 1) (TransCursor.up (.var qs)) (.lit false))))

variable {z i : Nat} {n bit : E} {ps qs : Wire} {r : Readout.Tests (val z i n) Nat}

private theorem eval_winner {a : Bus}
    (hq : ∀ j : Fin (val z i n), (Term.var qs).eval z (push j.val (arg i)) = rename a (qVar j))
    (j : Fin (val z i n)) :
    (winner n qs).eval z (push j.val (arg i)) = rename a (first j) := by
  rw [winner, Term.eval, first, rename, hq j, Term.eval, rename]
  refine congrArg (Words.Expr.and _) (congrArg Words.Expr.not ?_)
  apply eval_anyFin (wk z i j.val n)
  intro k
  rw [Term.eval, TransCursor.eval_up, hq k]
  change (if k.val < j.val then rename a (qVar k) else Words.Expr.lit false) = _
  split <;> rfl

/-- The last branch binds an atom index in the same environment as the
    outer disjunction for the bottom column. -/
def row (n s t bit : E) (ps qs : Wire) (c : E) : Term 1 :=
  let tag : Term 1 := .and (.not (.var s)) (.var t)
  let bot : Term 1 := .any n (.and (winner n qs) (.var ps))
  let top : Term 1 := .not (.any n (.var qs))
  let atom := TransCursor.get (.and (winner n qs) (.not (.var ps))) (c-7)
  .iteLt c 1 (.not (.or (.var s) (.var t))) <|
    .iteLt c 2 (.var s) <|
    .iteLt c 3 tag <|
    .iteLt c 4 (.and (.var s) (.var bit)) <|
    .iteLt c 5 (.and (.var s) (.not (.var bit))) <|
    .iteLt c 6 (.and tag bot) <|
    .iteLt c 7 (.and tag top) (.and tag atom)

private theorem eval_branch (c k : E) (u v : Term 1) :
    (Term.iteLt c k u v).eval z (arg i) =
      if val z i c < val z i k then u.eval z (arg i) else v.eval z (arg i) := rfl

theorem eval_row (s t c : E) (hb : val z i bit = r.bit)
    (hp : ∀ j : Fin (val z i n), wireVal z i ps j.val = r.p j)
    (hq : ∀ j : Fin (val z i n), wireVal z i qs j.val = r.q j)
    (hc : val z i c < val z i n + 7) :
    (row n s t bit ps qs c).eval z (arg i) =
      rename (pins (val z i s) (val z i t) r) (body (val z i n) (val z i c)) := by
  let a := pins (val z i s) (val z i t) r
  have p (j : Fin (val z i n)) :
      (Term.var ps).eval z (push j.val (arg i)) = rename a (pVar j) := by
    change Words.Expr.var (wireVal z i ps j.val) = .var (pins _ _ r (j.val+3))
    rw [hp j, pins, dite_eq_left j.isLt]
  have q (j : Fin (val z i n)) :
      (Term.var qs).eval z (push j.val (arg i)) = rename a (qVar j) := by
    change Words.Expr.var (wireVal z i qs j.val) = .var (pins _ _ r (val z i n+j.val+3))
    rw [hq j, pins, dite_eq_right (by omega : ¬val z i n+j.val < val z i n),
      Nat.add_sub_cancel_left, dite_eq_left j.isLt]
  have bot : (Term.any n (.and (winner n qs) (.var ps))).eval z (arg i) =
      rename a (anyFin (fun j : Fin (val z i n) => .and (first j) (pVar j))) := by
    apply eval_anyFin rfl
    intro j
    rw [Term.eval, eval_winner q j, p j]; rfl
  have top := eval_anyFin (n := n) (u := Term.var qs) rfl q
  simp only [row, eval_branch]
  match he : val z i c with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => exact congrArg (Words.Expr.and (.var (val z i s))) (congrArg Words.Expr.var hb)
  | 4 =>
    exact congrArg (Words.Expr.and (.var (val z i s)))
      (congrArg Words.Expr.not (congrArg Words.Expr.var hb))
  | 5 => exact congrArg (Words.Expr.and (rename a plane)) bot
  | 6 => exact congrArg (Words.Expr.and (rename a plane)) (congrArg Words.Expr.not top)
  | d+7 =>
    have hd : d < val z i n := by omega
    let j : Fin (val z i n) := ⟨d,hd⟩
    have atom : (TransCursor.get (.and (winner n qs) (.not (.var ps))) (c-7)).eval z (arg i) =
        rename a (.and (first j) (.not (pVar j))) := by
      have hj : (c-7).eval z (arg i) = j.val := by change val z i c - 7 = d; omega
      rw [TransCursor.eval_get, hj, Term.eval, eval_winner q j, Term.eval, p j]; rfl
    rw [body, dite_eq_left hd]
    exact congrArg (Words.Expr.and (rename a plane)) atom

#print axioms gate
#print axioms eval_row

end CCV.OutCursor.Decode
