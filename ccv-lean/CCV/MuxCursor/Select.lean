import CCV.MuxCursor.Embed

namespace CCV.MuxCursor.Code
open Registers Replay IndexExpr TreeCursor

variable {n v z i : Nat} {g : Gate}

/-- The selector reads the original ID only during loading. Later iterations
    use the saved flag, even if the selected loop overwrites its key. -/
private def branch (c : Expr 1) (l r : Loop (v+1)) : Loop (v+1) where
  key := 0
  load j := .iteLt 0 (c.rename (fun _ => 0)) (l.load j) (r.load j)
  test := .iteLt 0 (.var 0) l.test r.test
  step j := .iteLt 0 (.var 0) (l.step j) (r.step j)
  emit := .branch 0 (.var 0) l.emit r.emit

private theorem initial (c : Expr 1) (l r : Loop (v+1)) (kl : l.key = 0) (kr : r.key = 0) :
    (branch c l r).initial z i =
      if 0 < c.eval z (arg i) then l.initial z i else r.initial z i := by
  have e := c.eval_rename (fun _ => (0 : Fin (v+1))) z (arg i) (start 0 i) (fun _ => put_at ..)
  unfold Loop.initial branch
  dsimp only
  rw [kl, kr]
  split
  · rename_i h
    funext j
    rw [Expr.eval, e, ite_eq_left (show (0 : Expr (v+1)).eval z (start 0 i) < _ from h)]
  · rename_i h
    funext j
    rw [Expr.eval, e, ite_eq_right (show ¬(0 : Expr (v+1)).eval z (start 0 i) < _ from h)]

def select (c : Expr 1) (a b : Code) : Code :=
  let l := Embed.body (Nat.le_max_left a.arity b.arity) 1 a.body
  let r := Embed.body (Nat.le_max_right a.arity b.arity) 0 b.body
  ⟨max a.arity b.arity + 1, branch c l r, max 1 (max a.radius b.radius)⟩

theorem select_left (c : Expr 1) (a b : Code) : a.radius ≤ (select c a b).radius :=
  Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)

theorem select_right (c : Expr 1) (a b : Code) : b.radius ≤ (select c a b).radius :=
  Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)

private theorem left {c : Expr 1} {a b : Code} (on : 0 < c.eval z (arg i))
    (ha : a.Spec z i g) : (select c a b).Spec z i g := by
  let l := Embed.body (Nat.le_max_left a.arity b.arity) 1 a.body
  let r := Embed.body (Nat.le_max_right a.arity b.arity) 0 b.body
  have hr := select_left c a b
  have ht : 1 < (z+2)^(select c a b).radius :=
    Nat.lt_of_lt_of_le (show 1 < (z+2)^1 by rw [Nat.pow_one]; omega)
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..))
  refine ⟨Nat.lt_of_lt_of_le ha.1 (Nat.pow_le_pow_right (by omega) hr), ?_⟩
  change (branch c l r).Returns _ _ _ ((branch c l r).initial z i)
  rw [initial c l r rfl rfl, ite_eq_left on, Embed.initial]
  refine Embed.simulate (Nat.le_max_left ..) hr ht ?_ ?_ ?_ ha.2
  · intro x hx
    change (if 0 < x 0 then l.test.eval z x else r.test.eval z x) = _
    exact ite_eq_left (by omega)
  · intro x hx
    funext j
    change (if 0 < x 0 then (l.step j).eval z x else (r.step j).eval z x) = _
    exact ite_eq_left (by omega)
  · intro x hx
    change (if 0 < x 0 then l.emit.eval z x else r.emit.eval z x) = _
    exact ite_eq_left (by omega)

private theorem right {c : Expr 1} {a b : Code} (off : ¬0 < c.eval z (arg i))
    (hb : b.Spec z i g) : (select c a b).Spec z i g := by
  let l := Embed.body (Nat.le_max_left a.arity b.arity) 1 a.body
  let r := Embed.body (Nat.le_max_right a.arity b.arity) 0 b.body
  have hr := select_right c a b
  have ht : 0 < (z+2)^(select c a b).radius := Nat.pow_pos (by omega)
  refine ⟨Nat.lt_of_lt_of_le hb.1 (Nat.pow_le_pow_right (by omega) hr), ?_⟩
  change (branch c l r).Returns _ _ _ ((branch c l r).initial z i)
  rw [initial c l r rfl rfl, ite_eq_right off, Embed.initial]
  refine Embed.simulate (Nat.le_max_right ..) hr ht ?_ ?_ ?_ hb.2
  · intro x hx
    change (if 0 < x 0 then l.test.eval z x else r.test.eval z x) = _
    exact ite_eq_right (by omega)
  · intro x hx
    funext j
    change (if 0 < x 0 then (l.step j).eval z x else (r.step j).eval z x) = _
    exact ite_eq_right (by omega)
  · intro x hx
    change (if 0 < x 0 then l.emit.eval z x else r.emit.eval z x) = _
    exact ite_eq_right (by omega)

theorem select_spec {c : Expr 1} {a b : Code}
    (h : if 0 < c.eval z (arg i) then a.Spec z i g else b.Spec z i g) :
    (select c a b).Spec z i g := by
  split at h
  · exact left ‹_› h
  · exact right ‹_› h

#print axioms select_spec

end CCV.MuxCursor.Code
