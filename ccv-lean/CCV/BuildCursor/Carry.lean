import CCV.BuildCursor.CarryStep
import CCV.MuxCursor.Code

namespace CCV.BuildCursor.Carry
open IndexExpr Sharing Sharing.Cursor TreeCursor
open MuxCursor.Plan (frame eval_frame lift eval_lift)

private def shift : Mode → Nat
  | .minus => 6
  | _ => 5

/-- The remaining tree size is computed from `2^H`, with no exponentiation
    by a runtime expression in the generator. -/
def cells {v : Nat} (m : Mode) (pow : Expr v) : Expr v :=
  pow * pow * .lit (2 ^ shift m) - 1

theorem eval_cells {v z H : Nat} {pow : Expr v} {s : Registers.Bank v} (m : Mode)
    (hp : pow.eval z s = 2^H) : (cells m pow).eval z s = slots (height m H) := by
  change pow.eval z s * pow.eval z s * 2 ^ shift m - 1 = 2 ^ (height m H + 1) - 1
  rw [hp, ← Nat.pow_add, ← Nat.pow_add, ← Nat.two_mul]
  cases m <;> rfl

def load (m : Mode) (pow b j : Expr 1) : Fin 7 → Expr 7 :=
  frame (.var 0) (.lit (encode (start m)).tag) 0 0 (lift (cells m pow)) (lift b) (lift j)

def machine (m : Mode) (pow w n b j : Expr 1) (x y : Expr 2) : Loop 7 :=
  (program m pow w n x y).loop (load m pow b j)

def envelope (m : Mode) (pow n b : Expr 1) : Expr 1 :=
  let limit := b + cells m pow
  Expr.idNo + 10 + pow + n + limit + limit

def radius (m : Mode) (pow n b : Expr 1) (r : Nat) := max r ((envelope m pow n b).degree r)

def code (m : Mode) (pow w n b j : Expr 1) (x y : Expr 2) (r : Nat) : MuxCursor.Code :=
  ⟨7, machine m pow w n b j x y, radius m pow n b r⟩

theorem le_radius (m : Mode) (pow w n b j : Expr 1) (x y : Expr 2) (r : Nat) :
    r ≤ (code m pow w n b j x y r).radius := Nat.le_max_left ..

variable {m : Mode} {pow w n b j : Expr 1} {x y : Expr 2} {r z i H : Nat} {X Y : Bus}

theorem initial (hp : pow.eval z (arg i) = 2^H) :
    (machine m pow w n b j x y).initial z i =
      Node.rep i encode (height m H) (start m) (b.eval z (arg i)) (j.eval z (arg i)) := by
  change (fun t => (load m pow b j t).eval z (Registers.start 0 i)) = _
  unfold load
  rw [eval_frame, eval_lift, eval_lift, eval_lift, show Registers.start (0 : Fin 7) i 0 = i from rfl,
    eval_cells m hp]
  cases m <;> rfl

theorem bound (hi : i < (z+2)^r) (hp : pow.eval z (arg i) = 2^H) :
    let limit := b.eval z (arg i) + slots (height m H)
    i + 10 + 2^H + n.eval z (arg i) + limit + limit < (z+2)^(radius m pow n b r) := by
  dsimp only
  rw [← eval_cells m hp, ← hp]
  exact ((envelope m pow n b).small_of_bound r z (arg i) (fun _ => hi)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))).lt

theorem local_spec (hi : i < (z+2)^r) (hp : pow.eval z (arg i) = 2^H)
    (hx : ∀ t, t < w.eval z (arg i) → x.eval z (push t (arg i)) = X t)
    (hy : ∀ t, t < w.eval z (arg i) → y.eval z (push t (arg i)) = Y t) :
    Walker.Local (machine m pow w n b j x y) (radius m pow n b r) z
      (step m H (w.eval z (arg i)) (n.eval z (arg i)) (arithSrc (w.eval z (arg i)) X Y 0))
      (Node.rep i encode) (Node.valid (Fits H (n.eval z (arg i)))
        (b.eval z (arg i) + slots (height m H))) := by
  refine (program m pow w n x y).simulate (load m pow b j) z _ encode _
    (step_fits m H _ _ _) ?_ (eval_program hp hx hy)
  intro u hu
  have := encode_bound hu
  have small := bound (m := m) (n := n) (b := b) hi hp
  omega

/-- Only in-range bus positions are needed, even if the carry prefix exceeds
    the width. Out-of-range local ports follow `arithSrc` literally. -/
theorem spec_of_lt (hi : i < (z+2)^r) (hp : pow.eval z (arg i) = 2^H)
    (hx : ∀ t, t < w.eval z (arg i) → x.eval z (push t (arg i)) = X t)
    (hy : ∀ t, t < w.eval z (arg i) → y.eval z (push t (arg i)) = Y t)
    (hj : j.eval z (arg i) < slots (height m H)) :
    (code m pow w n b j x y r).Spec z i
      (cell m H (w.eval z (arg i)) (n.eval z (arg i)) X Y (b.eval z (arg i)) (j.eval z (arg i))) := by
  refine ⟨Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (le_radius ..)), ?_⟩
  change (machine m pow w n b j x y).Returns (radius m pow n b r) z _
    ((machine m pow w n b j x y).initial z i)
  rw [initial hp]
  apply (local_spec (m := m) (n := n) (b := b) (j := j) hi hp hx hy).correct
  exact ⟨by cases m <;> trivial, Nat.le_refl _, hj⟩

theorem spec (hi : i < (z+2)^r) (hp : pow.eval z (arg i) = 2^H)
    (hx : ∀ t, x.eval z (push t (arg i)) = X t)
    (hy : ∀ t, y.eval z (push t (arg i)) = Y t)
    (hj : j.eval z (arg i) < slots (height m H)) :
    (code m pow w n b j x y r).Spec z i
      (cell m H (w.eval z (arg i)) (n.eval z (arg i)) X Y (b.eval z (arg i)) (j.eval z (arg i))) :=
  spec_of_lt hi hp (fun t _ => hx t) (fun t _ => hy t) hj

#print axioms eval_cells
#print axioms initial
#print axioms local_spec
#print axioms spec_of_lt
#print axioms spec

end CCV.BuildCursor.Carry
