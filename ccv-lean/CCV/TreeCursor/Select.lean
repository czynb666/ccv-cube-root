import CCV.TreeCursor.Balanced

namespace CCV.TreeCursor.Patch
open Registers Replay IndexExpr

variable {p q : Patch} {n i : Nat} {g : Gate}

theorem Matches.transfer (h : p.Matches n i g) (kind : q.conj = p.conj)
    (len : q.len.eval n (arg i) = p.len.eval n (arg i))
    (cells : q.cells.eval n (arg i) = p.cells.eval n (arg i))
    (base : q.base.eval n (arg i) = p.base.eval n (arg i))
    (pos : q.pos.eval n (arg i) = p.pos.eval n (arg i))
    (bypass : q.bypass.eval n (arg i) = p.bypass.eval n (arg i))
    (leaf : ∀ x : Bank 6, x 0 = i → q.leaf.eval n x = p.leaf.eval n x)
    (direct : ∀ x : Bank 6, x 0 = i → q.direct.eval n x = p.direct.eval n x) :
    q.Matches n i g := by
  cases h with
  | direct on eq =>
    refine .direct (by rwa [bypass]) ?_
    rw [direct _ rfl, startFrame, len, cells, base, pos]
    exact eq
  | @tree src cut h f active hc hj hl eq =>
    refine .tree (src := src) (cut := cut) (f := f) (bypass.trans active) (cells.trans hc)
      (by rwa [pos]) ?_ ?_
    · intro off ho d b j hj
      rw [leaf _ rfl]
      exact hl off (by rwa [← len]) d b j hj
    · rwa [kind, len, base, pos]

/-- Dispatch on the original ID. The final leaf can repeat the same test
    because the descent preserves that ID. Both reducers have the same op. -/
def select (l r : Expr 1) (p q : Patch) : Patch where
  conj := p.conj
  len := .iteLt l r p.len q.len
  cells := .iteLt l r p.cells q.cells
  base := .iteLt l r p.base q.base
  pos := .iteLt l r p.pos q.pos
  leaf := .branch (lift l) (lift r) p.leaf q.leaf
  bypass := .iteLt l r p.bypass q.bypass
  direct := .branch (lift l) (lift r) p.direct q.direct

theorem select_matches {l r : Expr 1} (op : p.conj = q.conj)
    (h : if l.eval n (arg i) < r.eval n (arg i) then p.Matches n i g else q.Matches n i g) :
    (select l r p q).Matches n i g := by
  split at h
  · rename_i yes
    apply h.transfer (q := select l r p q) rfl
    all_goals first
      | exact ite_eq_left yes
      | intro x hx; simp only [select, GateExpr.eval, eval_lift, hx, ite_eq_left yes]
  · rename_i no
    apply h.transfer (q := select l r p q) op
    all_goals first
      | exact ite_eq_right no
      | intro x hx; simp only [select, GateExpr.eval, eval_lift, hx, ite_eq_right no]

#print axioms Matches.transfer
#print axioms select_matches

end CCV.TreeCursor.Patch
