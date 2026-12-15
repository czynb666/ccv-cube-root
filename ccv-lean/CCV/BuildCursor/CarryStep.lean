import CCV.BuildCursor.CarryFrame
import CCV.Sharing.CarryCursor

namespace CCV.BuildCursor.Carry
open IndexExpr Sharing Sharing.Cursor
open Registers (Bank)
open MuxCursor.Plan (eval_lift)

def encode : PC → Desc Nat
  | .sum => ⟨0, 0, 0⟩
  | .parity => ⟨1, 0, 0⟩
  | .carry => ⟨2, 0, 0⟩
  | .pass => ⟨3, 0, 0⟩
  | .cin => ⟨4, 0, 0⟩
  | .gen h a => ⟨5, 2^h, a⟩
  | .prop h a => ⟨6, 2^h, a⟩
  | .mix h a => ⟨7, 2^h, a⟩
  | .lhs a => ⟨8, 0, a⟩
  | .rhs a => ⟨9, 0, a⟩
  | .raw a => ⟨10, 0, a⟩

theorem encode_bound {u : PC} {H N : Nat} (hu : Fits H N u) :
    (encode u).tag + (encode u).span + (encode u).off ≤ 10 + 2^H + N := by
  have := Nat.two_pow_pos H
  cases u <;> simp only [encode, Fits, Nat.pow_succ] at * <;> omega

/-- Substitute a computed bit address while keeping the original query ID. -/
def readPin (x : Expr 2) (t : Expr 7) : Expr 7 :=
  x.subst (Fin.cases t (fun _ => .var 0))

theorem eval_readPin (x : Expr 2) (t : Expr 7) (z : Nat) (s : Bank 7) :
    (readPin x t).eval z s = x.eval z (push (t.eval z s) (arg (s 0))) := by
  rw [readPin, Expr.eval_subst]
  refine congrArg (fun y => x.eval z y) (funext fun k => ?_)
  cases k using Fin.cases <;> rfl

def source (w t : Expr 7) (x y : Expr 2) : Expr 7 :=
  .iteLt t w (readPin x t) (.iteLt t (w+w) (readPin y (t-w)) 0)

theorem eval_source {w : Expr 7} {x y : Expr 2} {z : Nat} {s : Bank 7} {X Y : Bus}
    (hx : ∀ a, a < w.eval z s → x.eval z (push a (arg (s 0))) = X a)
    (hy : ∀ a, a < w.eval z s → y.eval z (push a (arg (s 0))) = Y a) (t : Expr 7) :
    (source w t x y).eval z s = arithSrc (w.eval z s) X Y 0 (t.eval z s) := by
  rw [source, Expr.eval, Expr.eval, eval_readPin, eval_readPin, arithSrc]
  by_cases lt : t.eval z s < w.eval z s
  · rw [ite_eq_left lt, ite_eq_left lt, hx _ lt]
  rw [ite_eq_right lt, ite_eq_right lt]
  change (if t.eval z s < w.eval z s + w.eval z s then
    y.eval z (push (t.eval z s - w.eval z s) (arg (s 0))) else 0) = _
  split
  · exact hy _ (by omega)
  · rfl

/-- Only the tag dispatch is unrolled. `d` is the current power of two,
    reduced on a generate/propagate edge but retained on a mix edge. -/
def rule (m : Mode) (p n l r : Expr 7) (tag : Nat) : Node :=
  let d : Expr 7 := .var 2
  let a : Expr 7 := .var 3
  match tag with
  | 0 => .fork .xor ⟨1, 0, 0⟩ ⟨2, 0, 0⟩
  | 1 => .fork .xor ⟨8, 0, n⟩ ⟨9, 0, n⟩
  | 2 => .fork .or ⟨5, p, 0⟩ ⟨3, 0, 0⟩
  | 3 => .fork .and ⟨6, p, 0⟩ ⟨4, 0, 0⟩
  | 4 => .leaf (.lit (neg m))
  | 5 => .branch d 2
      (.branch a n (.fork .and ⟨8, 0, a⟩ ⟨9, 0, a⟩) (.leaf (.lit false)))
      (.fork .or ⟨5, d/2, a+d/2⟩ ⟨7, d/2, a⟩)
  | 6 => .branch d 2
      (.branch a n (.fork .xor ⟨8, 0, a⟩ ⟨9, 0, a⟩) (.leaf (.lit true)))
      (.fork .and ⟨6, d/2, a+d/2⟩ ⟨6, d/2, a⟩)
  | 7 => .fork .and ⟨6, d, a+d⟩ ⟨5, d, a⟩
  | 8 => .leaf (.bin .and l l)
  | 9 => if neg m then .fork .nand ⟨10, 0, a⟩ ⟨10, 0, a⟩ else .leaf (.bin .and r r)
  | _ => .leaf (.bin .and r r)

def dispatch (f : Nat → Node) : Nat → Node
  | 0 => f 0
  | k+1 => .branch (.var 1) (.lit (k+1)) (dispatch f k) (f (k+1))

theorem eval_dispatch (f : Nat → Node) (z : Nat) (s : Bank 7) (k : Nat) (ht : s 1 ≤ k) :
    (dispatch f k).eval z s = (f (s 1)).eval z s := by
  induction k with
  | zero => rw [dispatch, show s 1 = 0 by omega]
  | succ k ih =>
    rw [dispatch, Node.eval]
    change (if s 1 < k+1 then _ else _) = _
    split
    · exact ih (by omega)
    · rw [show s 1 = k+1 by omega]

theorem eval_rule {m : Mode} {p n l r : Expr 7} {z H W N : Nat} {s : Bank 7} {src : Bus}
    (u : PC) (hd : s 2 = (encode u).span) (ha : s 3 = (encode u).off)
    (hp : p.eval z s = 2^H) (hn : n.eval z s = N)
    (hl : l.eval z s = src (left m W (encode u).off))
    (hr : r.eval z s = src (right m W (encode u).off)) :
    (rule m p n l r (encode u).tag).eval z s = (step m H W N src u).map encode := by
  cases u with
  | sum | cin => rfl
  | parity | carry | pass | mix | lhs | raw =>
    simp only [encode, rule, Node.eval, GateExpr.eval, Desc.eval,
      Expr.eval, hd, ha, hp, hn, hl, hr]
    rfl
  | rhs a =>
    cases m <;> simp only [encode, rule, neg, Bool.false_eq_true, ite_false, ite_true,
      Node.eval, GateExpr.eval, Desc.eval, Expr.eval, ha, hr] <;> rfl
  | gen h a | prop h a =>
    cases h with
    | zero =>
      simp only [encode, rule, Node.eval, Desc.eval, Expr.eval, hd, ha, hn,
        Nat.pow_zero, Nat.one_lt_succ_succ, ite_true, step]
      by_cases lt : a < N <;> simp only [lt, ite_true, ite_false] <;> rfl
    | succ h =>
      have hp2 := Nat.two_pow_pos h
      have ge : ¬2^(h+1) < 2 := by rw [Nat.pow_succ]; omega
      have half : 2^(h+1)/2 = 2^h := by rw [Nat.pow_succ]; omega
      have read : (Expr.var 2 / 2 : Expr 7).eval z s = s 2 / 2 := rfl
      simp only [encode, rule, Node.eval, Desc.eval, Expr.eval, read, hd, ha, ge, ite_false, half]
      rfl

def addrL (m : Mode) (w : Expr 7) : Expr 7 := match m with
  | .test => w + .var 3
  | _ => .var 3

def addrR (m : Mode) (w : Expr 7) : Expr 7 := match m with
  | .test => .var 3
  | _ => w + .var 3

def program (m : Mode) (pow w n : Expr 1) (x y : Expr 2) : Node :=
  let W := MuxCursor.Plan.lift w
  dispatch (rule m (MuxCursor.Plan.lift pow) (MuxCursor.Plan.lift n)
    (source W (addrL m W) x y) (source W (addrR m W) x y)) 10

theorem eval_program {m : Mode} {pow w n : Expr 1} {x y : Expr 2} {z i H : Nat} {X Y : Bus}
    (hp : pow.eval z (arg i) = 2^H)
    (hx : ∀ t, t < w.eval z (arg i) → x.eval z (push t (arg i)) = X t)
    (hy : ∀ t, t < w.eval z (arg i) → y.eval z (push t (arg i)) = Y t)
    (u : PC) (k b j : Nat) :
    (program m pow w n x y).eval z (Node.state i (encode u) k b j) =
      (step m H (w.eval z (arg i)) (n.eval z (arg i)) (arithSrc (w.eval z (arg i)) X Y 0) u).map encode := by
  let s := Node.state i (encode u) k b j
  let W := MuxCursor.Plan.lift w
  have ht : s 1 ≤ 10 := by change (encode u).tag ≤ 10; cases u <;> simp [encode]
  have hw : W.eval z s = w.eval z (arg i) := eval_lift w z s
  have read (t : Expr 7) : (source W t x y).eval z s = arithSrc (w.eval z (arg i)) X Y 0 (t.eval z s) := by
    rw [← hw]
    exact eval_source (fun a h => hx a (hw ▸ h)) (fun a h => hy a (hw ▸ h)) t
  unfold program
  rw [eval_dispatch _ z s 10 ht]
  refine eval_rule u rfl rfl ((eval_lift pow z s).trans hp) (eval_lift n z s) ?_ ?_
  · rw [read]
    have e : (addrL m W).eval z s = left m (W.eval z s) (encode u).off := by cases m <;> rfl
    rw [e, hw]
  · rw [read]
    have e : (addrR m W).eval z s = right m (W.eval z s) (encode u).off := by cases m <;> rfl
    rw [e, hw]

#print axioms encode_bound
#print axioms eval_program

end CCV.BuildCursor.Carry
