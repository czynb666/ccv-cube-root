import CCV.AluCursor.Multiply

namespace CCV.AluCursor
open BuildCursor StageCursor IndexExpr

variable {z i : Nat} {x y : Cols} {X Y : Nat → Sharing.Bus}

theorem zdot_stride (W n b : E) (hx : ColsOK z i x X) (hy : ColsOK z i y Y) :
    val z i (zdot W n x y b).size = val z i (Sizes.zdot (.ofExpr W) (.ofExpr n)).term :=
  (zdot_models W n hx hy b).size.trans ((Sharing.sDotWordB_size ..).trans
    ((Sizes.zdot (.ofExpr W) (.ofExpr n)).spec z (arg i)).symm)

private theorem dot_leaf (H w n b : Nat) (f g : Nat → Sharing.Bus) :
    let a := b + n * Sharing.sMulWordN H w
    (Sharing.sDotWordB H 0 w n f g b).out = if n = 0 then fun _ => a else
      Sharing.signWire (2*w) a (Sharing.sMulWordB H w (f 0) (g 0) b).out := by
  intro a
  let atBase (c : Nat) := if n = 0 then fun _ : Nat => a else
    Sharing.signWire (2*w) a (Sharing.sMulWordB H w (f 0) (g 0) c).out
  exact congrArg atBase (show b + 0 * Sharing.sMulWordN H w = b by rw [Nat.zero_mul, Nat.add_zero])

/-- No merge is allocated when there are zero or one products. A zero-width
    singleton uses the summation literal *after* the product, not its base. -/
theorem zdot_short (W n b : E) (hn : val z i n ≤ 1)
    (hx : ColsOK z i x X) (hy : ColsOK z i y Y) :
    let w := val z i W
    let H := SeriesDag.dotH w (val z i n)
    let rows := val z i n * Sharing.sMulWordN H w
    let a := val z i b + rows
    val z i (zdot W n x y b).size = rows + 1 ∧
      BusOK z i (zdot W n x y b).out (if val z i n = 0 then fun _ => a else
        Sharing.signWire (2*w) a (Sharing.sMulWordB H w (X 0) (Y 0) (val z i b)).out) := by
  have h := zdot_models W n hx hy b
  have ht : Series.rounds (val z i n) = 0 := ite_eq_left hn
  rw [SeriesDag.zdotB, ht] at h
  have ho := h.out
  rw [dot_leaf] at ho
  exact ⟨h.size, ho⟩

example (hx : ColsOK z i x X) (hy : ColsOK z i y Y) (b : E) (j : Nat) :
    wireVal z i (zdot 0 1 x y b).out j = val z i b + 1 := by
  refine ((zdot_short 0 1 b (Nat.le_refl 1) hx hy).2 j).trans ?_
  change val z i b + 1 * Sharing.sMulWordN 0 0 = _
  rw [show Sharing.sMulWordN 0 0 = 1 by rfl]

example (hx : ColsOK z i x X) (b : E) :
    wireVal z i (signedSum 4 1 0 3 1 x b).out 17 = X 0 2 :=
  (signedSum_models (H := 2) (t := 0) (P := 4) (T := 1) 0 3 1 rfl rfl rfl hx b).out 17

#print axioms zdot_stride
#print axioms zdot_short

end CCV.AluCursor
