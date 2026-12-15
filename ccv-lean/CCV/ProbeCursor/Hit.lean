import CCV.MixedDigits.Raw
import CCV.MixedInvRoute.Decision
import CCV.RowCursor.Term

namespace CCV.ProbeCursor
open IndexExpr Registers RowCursor
open MixedDigits.Dictionary (encodeOp)

variable {v w : Nat}

namespace Hit
open MixedDigits.Labels
open MixedDigits.Control (eqE eval_eqE)

/-- Mark *before* fetching: the default blank and `inv 0` have the same view.
    Zero means a miss, while a present inverse of parent p gets p+1. -/
private def mark (u : Code v) : Code v :=
  { u with tag := choose u.tag.term 0 (u.p + 1) }

private def markCell (u : Cell Nat) : Cell Nat :=
  { u with tag := if u.tag < 1 then u.p + 1 else 0 }

private theorem map_mark (xs : List (Code v)) (z : Nat) (d : Bank v) :
    (xs.map mark).map (mean z d) = (xs.map (mean z d)).map markCell := by
  rw [List.map_map, List.map_map]
  apply congrArg (fun f => xs.map f)
  funext u
  simp only [Function.comp_apply, mean, Cell.map, mark, choose, markCell, u.tag.spec]
  rfl

private def encoded (q : Option (Cell Nat)) : Nat :=
  ((q.map markCell).getD ⟨0,0,0,0,0⟩).tag

private theorem encoded_hit (target : Nat) (x y : Fin (w+1)) (q : Option (Slots.Mix.Node (w+1))) :
    decide (encoded (q.map (view x y)) = target + 1) = MixedInvRoute.hit target q := by
  cases q with
  | none => rfl
  | some row =>
    cases row with
    | src o => cases o <;> rfl
    | un o a =>
      cases o with
      | inv =>
        change decide (a+1 = target+1) = decide (a = target)
        simp
      | lin o => cases o <;> rfl
    | bin o a b =>
      cases o with
      | seed u => rcases u with (_|_) | (_|_|_) <;> rfl
      | addLc f => cases f <;> rfl
      | _ => rfl

private def slot (tag j a b x y start : Expr v) : Code v :=
  table tag (fun h => fetch j ((blocks (.ofExpr a) (.ofExpr b) (.ofExpr x) (.ofExpr y)
    (.ofExpr start) h).map mark)) 16

private theorem eval_slot (tag j a b x y start : Expr v) (z : Nat) (d : Bank v) :
    (slot tag j a b x y start).tag.term.eval z d = encoded
      (layout (tag.eval z d) (a.eval z d) (b.eval z d) (x.eval z d) (y.eval z d)
        (start.eval z d))[j.eval z d]? := by
  rw [Form.spec]
  change (mean z d (slot tag j a b x y start)).tag = _
  rw [slot, table_eval]
  split
  · rw [fetch_eval, map_mark, blocks_eval, List.getElem?_map]; rfl
  next h => rw [layout_large (Nat.le_of_not_lt h), List.getElem?_nil]; rfl

private def parent (n X Y j tag p q a b s t c start left right : Expr v) : Expr v :=
  let first := left - 1
  let second := eqE p q first (right - 1)
  let x := eqE tag 12 (clipE n s) a
  let y := eqE tag 12 (clipE n (eqE Y X s t)) b
  (slot (normE n tag a b c) j first second x y start).tag.term

private theorem eval_parent (n X Y j tag p q a b s t c start left right : Expr v)
    (z : Nat) (d : Bank v) (target : Nat) (x y : Fin (w+1))
    (hn : n.eval z d = w+1) (hx : X.eval z d = x.val) (hy : Y.eval z d = y.val)
    (C : Bool) (hc : c.eval z d = C.toNat) (l u : Option Nat)
    (hl : left.eval z d = encodeOp l) (hu : right.eval z d = encodeOp u) :
    decide ((parent n X Y j tag p q a b s t c start left right).eval z d = target+1) =
      MixedProbe.lookup x y (MixedInvRoute.hit target) (j.eval z d)
        ⟨tag.eval z d, p.eval z d, q.eval z d, a.eval z d, b.eval z d, fun _ => 0⟩
        (s.eval z d) (t.eval z d) C (start.eval z d) l u := by
  have hclip (e : Expr v) : (clipE n e).eval z d = clip (w+1) (e.eval z d) := by
    change (if e.eval z d < n.eval z d then e.eval z d else 0) = _
    rw [hn]; rfl
  have hop (e : Expr v) (o : Option Nat) (he : e.eval z d = encodeOp o) :
      (e-1).eval z d = o.getD 0 := by
    change e.eval z d - 1 = _
    rw [he]; cases o <;> rfl
  have hb : decide (c.eval z d = 1) = C := by rw [hc]; cases C <;> rfl
  change _ = MixedInvRoute.hit target (localRows x y
    ⟨tag.eval z d, p.eval z d, q.eval z d, a.eval z d, b.eval z d, fun _ => 0⟩
    (s.eval z d) (t.eval z d) C (start.eval z d) l u)[j.eval z d]?
  rw [← encoded_hit target x y, ← List.getElem?_map, layout_eq, parent, eval_slot, eval_normE]
  simp only [eval_eqE, hclip, hop left l hl, hop right u hu, hn, hx, hy, hb]
  rfl

private def same (a b : Expr v) : Term v :=
  .iteLt a b (.lit false) (.iteLt b a (.lit false) (.lit true))

private theorem eval_same (a b : Expr v) (z : Nat) (d : Bank v) :
    (same a b).eval z d = .lit (decide (a.eval z d = b.eval z d)) := by
  simp only [same, Term.eval]
  split
  · rw [decide_eq_false (by omega)]
  split
  · rw [decide_eq_false (by omega)]
  · rw [decide_eq_true (by omega)]

end Hit

def hitTerm (k target j tag p q a b s t c start left right : Expr v) : Term v :=
  Hit.same (Hit.parent (k+1) 0 0 j tag p q a b s t c start left right) (target+1)

theorem eval_hitTerm (k target j tag p q a b s t c start left right : Expr v)
    (z : Nat) (d : Bank v) (_hn : 3 ≤ k.eval z d + 1) (C : Bool) (hc : c.eval z d = C.toNat)
    (l u : Option Nat) (hl : left.eval z d = encodeOp l) (hu : right.eval z d = encodeOp u) :
    (hitTerm k target j tag p q a b s t c start left right).eval z d =
      .lit (MixedProbe.lookup (0 : Fin (k.eval z d + 1)) 0 (MixedInvRoute.hit (target.eval z d))
        (j.eval z d) ⟨tag.eval z d, p.eval z d, q.eval z d, a.eval z d, b.eval z d, fun _ => 0⟩
        (s.eval z d) (t.eval z d) C (start.eval z d) l u) := by
  rw [hitTerm, Hit.eval_same]
  exact congrArg Words.Expr.lit (Hit.eval_parent (k+1) 0 0 j tag p q a b s t c start left right
    z d (target.eval z d) (0 : Fin (k.eval z d + 1)) 0 rfl rfl rfl C hc l u hl hu)

#print axioms eval_hitTerm

end CCV.ProbeCursor
