import CCV.BuildCursor.Carry
import CCV.Sharing.ArithSigned
import CCV.StageCursor.Operators

namespace CCV.OutCursor
open BuildCursor
open Sharing (Bus arithSrc rhsPorts slots sleB)

namespace Signed
open Sharing.Cursor (PC View Fits view walk walk_correct)
open Words (CarryMap flipSign)

private def signBit (w a pin : Nat) (raw : PC) : View PC :=
  if a+1 = w then .fork .nand raw raw else .leaf (.bin .and pin pin)

/-- Comparison enters at `carry`, leaving the sum and parity tags free for
    the two original sign-bit taps. `rhs` still negates its `raw` child. -/
def next (H w : Nat) (src : Bus) : PC → View PC
  | .sum => .leaf (.bin .and (src (w+(w-1))) (src (w+(w-1))))
  | .parity => .leaf (.bin .and (src (w-1)) (src (w-1)))
  | .lhs a => signBit w a (src (w+a)) .sum
  | .raw a => signBit w a (src a) .parity
  | u => Sharing.Cursor.step .test H w w src u

private def tree (w : Nat) :=
  CarryMap.tree (flipSign w (rhsPorts w)) (Words.invWord (flipSign w .var)) w

private def meaning (H w : Nat) : PC → Words.Expr
  | .sum => rhsPorts w (w-1)
  | .parity => .var (w-1)
  | .carry => Words.sle H w .var (rhsPorts w)
  | .pass => .and (tree w H 0).p (.lit true)
  | .cin => .lit true
  | .gen h a => (tree w h a).g
  | .prop h a => (tree w h a).p
  | .mix h a => .and (tree w h (a+2^h)).p (tree w h a).g
  | .lhs a => flipSign w (rhsPorts w) a
  | .rhs a => .not (flipSign w .var a)
  | .raw a => flipSign w .var a

private theorem sim (H w : Nat) (src : Bus) (u : PC) :
    view src (meaning H w u) = (next H w src u).map (meaning H w) := by
  cases u with
  | gen h a | prop h a =>
    cases h with
    | zero =>
      by_cases ha : a < w <;> simp only [meaning, tree, CarryMap.tree, next,
        Sharing.Cursor.step, ha, ite_true, ite_false] <;> rfl
    | succ => rfl
  | lhs a | raw a =>
    simp only [meaning, next, signBit, flipSign]
    split
    · subst w; rfl
    · rfl
  | _ => rfl

theorem gate_eq (H w : Nat) (X Y : Bus) (b j : Nat) :
    (sleB H w X Y b).gate j = walk (next H w (arithSrc w X Y 0)) (2*H+5) .carry b j :=
  (walk_correct _ _ (sim H w (arithSrc w X Y 0)) _ .carry b j).symm

private theorem fits (H w : Nat) (src : Bus) (u : PC) (hu : Fits H w u) :
    (next H w src u).Both (Fits H w) := by
  have h := Sharing.Cursor.step_fits .test H w w src u hu
  cases u with
  | sum | parity => trivial
  | lhs | raw => simp only [next, signBit]; split <;> simp only [View.Both, Fits, and_self]
  | _ => exact h

open IndexExpr
open Carry (Desc Node encode)
open MuxCursor.Plan (lift eval_lift frame eval_frame)

private def tap (pin : Expr 7) : Node := .leaf (.bin .and pin pin)

private def signNode (w pin : Expr 7) (raw : PC) : Node :=
  let t : Expr 7 := .var 3 + 1
  let d := encode raw
  let child : Desc (Expr 7) := ⟨.lit d.tag, .lit d.span, .lit d.off⟩
  .branch t w (tap pin) (.branch w t (tap pin) (.fork .nand child child))

private theorem eval_signNode (w pin : Expr 7) (raw : PC) (z : Nat) (s : Registers.Bank 7) :
    (signNode w pin raw).eval z s = (signBit (w.eval z s) (s 3) (pin.eval z s) raw).map encode := by
  have ht : (Expr.var 3 + 1 : Expr 7).eval z s = s 3 + 1 := rfl
  simp only [signNode, Node.eval, ht, signBit]
  by_cases h : s 3 + 1 = w.eval z s
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  · rw [ite_eq_right h]
    split
    · rfl
    · rw [ite_eq_left (by omega)]; rfl

/-- Only the two taps and the two sign tests differ from unsigned comparison. -/
private def rule (p w : Expr 7) (src : Expr 7 → Expr 7) : Nat → Node
  | 0 => tap (src (w+(w-1)))
  | 1 => tap (src (w-1))
  | 8 => signNode w (src (w + .var 3)) .sum
  | 10 => signNode w (src (.var 3)) .parity
  | k => Carry.rule .test p w (src (w + .var 3)) (src (.var 3)) k

private theorem eval_rule {p w : Expr 7} {read : Expr 7 → Expr 7} {z H : Nat}
    {s : Registers.Bank 7} {src : Bus} (u : PC)
    (hd : s 2 = (encode u).span) (ha : s 3 = (encode u).off)
    (hp : p.eval z s = 2^H) (hr : ∀ t, (read t).eval z s = src (t.eval z s)) :
    (rule p w read (encode u).tag).eval z s = (next H (w.eval z s) src u).map encode := by
  have hl : (read (w + .var 3)).eval z s = src (w.eval z s + (encode u).off) :=
    (hr _).trans (congrArg (fun a => src (w.eval z s + a)) ha)
  have hx : (read (.var 3)).eval z s = src (encode u).off := (hr _).trans (congrArg src ha)
  have core := Carry.eval_rule (m := .test) (W := w.eval z s) (n := w) u hd ha hp rfl hl hx
  cases u with
  | sum | parity =>
    simp only [encode, rule, tap, Node.eval, GateExpr.eval, hr]
    rfl
  | lhs | raw =>
    simp only [encode, rule, eval_signNode, hl, hx, ha]
    rfl
  | _ => exact core

private def program (p w : E) (x y : Wire) : Node :=
  Carry.dispatch (rule (lift p) (lift w) (fun t => Carry.source (lift w) t x y)) 10

variable {z i H r : Nat} {p w b j : E} {x y : Wire} {X Y : Bus}

private theorem eval_program (hp : val z i p = 2^H) (hx : BusOK z i x X) (hy : BusOK z i y Y)
    (u : PC) (k a t : Nat) :
    (program p w x y).eval z (Node.state i (encode u) k a t) =
      (next H (val z i w) (arithSrc (val z i w) X Y 0) u).map encode := by
  let s := Node.state i (encode u) k a t
  have ht : s 1 ≤ 10 := by change (encode u).tag ≤ 10; cases u <;> simp [encode]
  have hw : (lift w).eval z s = val z i w := eval_lift w z s
  unfold program
  rw [Carry.eval_dispatch _ z s 10 ht, ← hw]
  exact eval_rule u rfl rfl ((eval_lift p z s).trans hp)
    (Carry.eval_source (fun a _ => hx a) (fun a _ => hy a))

/-- The padded height is the same as for subtraction, but the initial
    descriptor is `carry`, not `sum`. No patch precedes the comparison. -/
def cells (p : E) : E := Carry.cells .minus p

theorem eval_cells (hp : val z i p = 2^H) : val z i (cells p) = slots (2*H+5) :=
  Carry.eval_cells .minus hp

private def load (p b j : E) : Fin 7 → Expr 7 :=
  frame (.var 0) (.lit (encode .carry).tag) 0 0 (lift (cells p)) (lift b) (lift j)

private def machine (p w b j : E) (x y : Wire) : TreeCursor.Loop 7 :=
  (program p w x y).loop (load p b j)

private theorem initial (hp : val z i p = 2^H) :
    (machine p w b j x y).initial z i =
      Node.rep i encode (2*H+5) .carry (val z i b) (val z i j) := by
  change (fun t => (load p b j t).eval z (Registers.start 0 i)) = _
  unfold load
  rw [eval_frame, eval_lift, eval_lift, eval_lift, show Registers.start (0 : Fin 7) i 0 = i from rfl,
    show (cells p).eval z (arg i) = slots (2*H+5) from eval_cells hp]
  rfl

private theorem local_spec (hi : i < (z+2)^r) (hp : val z i p = 2^H)
    (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    TreeCursor.Walker.Local (machine p w b j x y) (Carry.radius .minus p w b r) z
      (next H (val z i w) (arithSrc (val z i w) X Y 0)) (Node.rep i encode)
      (Node.valid (Fits H (val z i w)) (val z i b + slots (2*H+5))) := by
  refine (program p w x y).simulate (load p b j) z _ encode _ (fits H _ _) ?_
    (eval_program hp hx hy)
  intro u hu
  have h := Carry.encode_bound hu
  have small := Carry.bound (m := .minus) (n := w) (b := b) hi hp
  simp only [Sharing.Cursor.height] at small
  unfold val at h ⊢
  omega

def code (p w b j : E) (x y : Wire) (r : Nat) : MuxCursor.Code :=
  ⟨7, machine p w b j x y, Carry.radius .minus p w b r⟩

theorem spec (hi : i < (z+2)^r) (hp : val z i p = 2^H)
    (hx : BusOK z i x X) (hy : BusOK z i y Y) (hj : val z i j < slots (2*H+5)) :
    (code p w b j x y r).Spec z i ((sleB H (val z i w) X Y (val z i b)).gate (val z i j)) := by
  refine ⟨Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..)), ?_⟩
  change (machine p w b j x y).Returns (Carry.radius .minus p w b r) z _
    ((machine p w b j x y).initial z i)
  rw [initial hp, gate_eq]
  apply (local_spec (w := w) (b := b) (j := j) hi hp hx hy).correct
  exact ⟨trivial, Nat.le_refl _, hj⟩

#print axioms gate_eq
#print axioms spec

end Signed

def sle : StageCursor.Binary E := fun p w x y b =>
  let s := Signed.cells p
  ⟨s, b+(s-1), fun j => Signed.code p w b j x y⟩

theorem sle_models : StageCursor.BinSpec PinOK sle Sharing.sleB := by
  intro z i H p w x X y Y hp hx hy b
  have hs := Signed.eval_cells hp
  refine ⟨hs, congrArg (fun s => val z i b + (s-1)) hs, ?_⟩
  intro j r hi hj
  exact Signed.spec (w := w) (b := b) (j := j) hi hp hx hy hj

#print axioms sle_models

end CCV.OutCursor
