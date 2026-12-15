import CCV.ProbeCursor.Fields
import CCV.ProbeCursor.Hit
import CCV.ProbeCursor.Key
import CCV.BuildCursor.Core

namespace CCV.ProbeCursor.Rows
open IndexExpr Registers RowCursor BuildCursor
open Encoding.Extra.Mixed (Record)
open MixedDigits.Dictionary (encodeOp)

set_option autoImplicit false

private def values {N : Nat} (h : Record N) (s t : Nat) (c : Bool) (start : Nat)
    (l u : Option Nat) (d : Bank 3) : Bank 14 :=
  push (encodeOp u) (push (encodeOp l) (push start (push c.toNat
    (push t (push s (push h.b (push h.a (push h.q (push h.p (push h.tag d))))))))))

private theorem nested {M Q N R z : Nat} {X Y : Fin N}
    {m P n r x y : Expr 3} {d : Bank 3} {body : Term 14}
    {F : Record N → Nat → Nat → MixedProbe.Fields}
    (hm : m.eval z d = M) (hp : P.eval z d = Q) (hn : n.eval z d = N) (hr : r.eval z d = R)
    (hx : x.eval z d = X.val) (hy : y.eval z d = Y.val)
    (hf : ∀ h s t c j l u, body.eval z (values h s t c j l u d) = F h s t c j l u) :
    (fieldsTerm m P n r x y body).eval z d =
      MixedProbe.readWords M Q R X Y fun h s t => MixedProbe.fields M Q N R (F h s t) := by
  subst M Q N R
  rw [eval_fieldsTerm m P n r x y body z d X Y hx hy]
  refine congrArg (MixedProbe.readWords _ _ _ X Y) (funext fun h => funext fun s => funext fun t => ?_)
  exact congrArg (MixedProbe.fields _ _ _ _) (funext fun c => funext fun j =>
    funext fun l => funext fun u => hf h s t c j l u)

-- Two outer binders (record and slot) precede the eleven short fields.
private def outer (e : E) : Expr 14 := e.wk.wk.wk.wk.wk.wk.wk.wk.wk.wk.wk.wk.wk

variable {z i : Nat}

private theorem eval_outer {N : Nat} (e : E) (h : Record N) (s t : Nat) (c : Bool) (start : Nat)
    (l u : Option Nat) (a r : Nat) :
    (outer e).eval z (values h s t c start l u (push a (push r (arg i)))) = val z i e := by
  simp only [outer, values, TransCursor.eval_shift]

private theorem shift (e : E) (a r : Nat) : e.wk.wk.eval z (push a (push r (arg i))) = val z i e := by
  rw [Expr.eval_wk, Expr.eval_wk]; rfl

private theorem dimension (k : E) (a r : Nat) :
    (k.wk.wk+1).eval z (push a (push r (arg i))) = val z i k+1 :=
  congrArg (· + 1) (shift k a r)

def flag (m P k target : E) : Term 3 :=
  fieldsTerm m.wk.wk P.wk.wk (k.wk.wk+1) (.var 1) 0 0 <|
    hitTerm (outer k) (outer target) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6)
      (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)

def read (m P k x y : E) : Term 3 :=
  fieldsTerm m.wk.wk P.wk.wk (k.wk.wk+1) (.var 1) x.wk.wk y.wk.wk <|
    .var (virtual (outer m) (outer P) (outer k) (.var 11) (.var 10) (.var 9) (.var 8)
      (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))

theorem eval_flag (m P k target : E) (hn : 3 ≤ val z i k+1) (r : Fin (val z i P)) (a : Fin 17) :
    (flag m P k target).eval z (push a.val (push r.val (arg i))) =
      MixedProbe.localBit (val z i m) (0 : Fin (val z i k + 1)) 0
        (MixedInvRoute.hit (val z i target)) r a := by
  unfold flag MixedProbe.localBit
  apply nested (shift m _ _) (shift P _ _) (dimension k _ _) rfl rfl rfl
  intro h s t c j l u
  have hk := eval_outer (z := z) (i := i) k h s t c j l u a.val r.val
  rw [eval_hitTerm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [hk]; exact hn) c rfl l u rfl rfl,
    hk, eval_outer]
  rfl

theorem eval_read (m P k x y : E) {X Y : Fin (val z i k+1)}
    (hx : val z i x = X.val) (hy : val z i y = Y.val) (r : Fin (val z i P)) (a : Fin 17) :
    (read m P k x y).eval z (push a.val (push r.val (arg i))) =
      MixedDigits.Dictionary.source (val z i m) X Y r a := by
  unfold read MixedDigits.Dictionary.source
  apply nested (shift m _ _) (shift P _ _) (dimension k _ _) rfl
    ((shift x _ _).trans hx) ((shift y _ _).trans hy)
  intro h s t c j l u
  rw [Term.eval, eval_virtual _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c l u rfl rfl rfl,
    eval_outer, eval_outer, eval_outer]
  rfl

#print axioms eval_flag
#print axioms eval_read
end CCV.ProbeCursor.Rows
