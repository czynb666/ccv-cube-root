import CCV.MuxCursor.Code
import CCV.MuxCursor.Tree

namespace CCV.MuxCursor.Plan
open Registers Sharing IndexExpr SeriesDag.Encoded

variable (a : Plan)

/-- Reserve both leaf counts as well as the tag bias, even though only
    one count is live at a time. -/
def envelope : Expr 1 :=
  a.port + 2 + closed a.count + Rows.rounds (closed a.count) + a.cells + a.base + a.pos

def code (r : Nat) : Code := ⟨7, a.machine, max r (a.envelope.degree r)⟩

theorem radius_le (r : Nat) : r ≤ (a.code r).radius := Nat.le_max_left ..

variable {a} {r z i p M h b j : Nat} {src : Bus}

theorem Wired.spec (w : a.Wired z p M src) (hi : i < (z+2)^r)
    (port : a.port.eval z (arg i) = p) (cells : a.cells.eval z (arg i) = slots h)
    (base : a.base.eval z (arg i) = b) (pos : a.pos.eval z (arg i) = j) (hj : j < slots h) :
    (a.code r).Spec z i (Sharing.slot src h (muxExpr M) b j) := by
  have small := (a.envelope.small_of_bound r z (arg i) (fun _ => hi)
    (Nat.pow_le_pow_right (by omega) (show a.envelope.degree r ≤ (a.code r).radius
      from Nat.le_max_right ..))).lt
  change a.port.eval z (arg i) + 2 + (closed a.count).eval z (arg i) +
    (Rows.rounds (closed a.count)).eval z (arg i) + a.cells.eval z (arg i) +
    a.base.eval z (arg i) + a.pos.eval z (arg i) < _ at small
  rw [Rows.eval_rounds, eval_closed, w.count, port, cells, base, pos] at small
  refine ⟨Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (a.radius_le r)), ?_⟩
  change a.machine.Returns _ _ _ (a.machine.initial z i)
  rw [initial, w.count, port, cells, base, pos]
  exact w.slot hj small

#print axioms Wired.spec

end CCV.MuxCursor.Plan
