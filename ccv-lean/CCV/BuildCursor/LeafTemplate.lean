import CCV.IndexExpr.Gate
import CCV.Sharing.Patch

namespace CCV.BuildCursor.Leaf
open IndexExpr Registers Sharing Replay

variable {v z : Nat} {s : Bank v}

/-- A fixed tree shape is built at elaboration time. The base and local
    query number, including those of every child, remain symbolic. -/
abbrev Cell (v : Nat) := Expr v → Expr v → GateExpr v

def Renders (z : Nat) (s : Bank v) (h : Nat) (t : Cell v) (g : Nat → Nat → Gate) : Prop :=
  ∀ b j : Expr v, j.eval z s < slots h → (t b j).eval z s = g (b.eval z s) (j.eval z s)

def pin (h : Nat) (a : Expr v) : Cell v := fun _ j =>
  .branch j (.lit (slots h - 1)) (.lit false) (.bin .and a a)

theorem render_pin (h : Nat) {a : Expr v} {src : Bus} {i : Nat}
    (ha : a.eval z s = src i) : Renders z s h (pin h a) (slot src h (.var i)) := by
  intro b j hj
  rw [slot, padGate]
  change (if j.eval z s < slots h - 1 then Gate.lit false else
    Gate.bin .and (a.eval z s) (a.eval z s)) = _
  rw [ha]
  split
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega)]

def node (h : Nat) (op : Op) (l r : Cell v) : Cell v := fun b j =>
  let n := Expr.lit (v := v) (slots h)
  let k := Expr.lit (v := v) (slots h - 1)
  .branch j n (l b j) (.branch j (.lit (slots h + slots h)) (r (b+n) (j-n))
    (.bin op (b+k) (b+n+k)))

theorem render_node (h : Nat) (op : Op) {l r : Cell v} {L R : Nat → Nat → Gate}
    (hl : Renders z s h l L) (hr : Renders z s h r R) :
    Renders z s (h+1) (node h op l r)
      (fun b => nodeGate h b op (L b) (R (b+slots h))) := by
  intro b j _
  let n := Expr.lit (v := v) (slots h)
  change (if j.eval z s < slots h then (l b j).eval z s else
    if j.eval z s < slots h + slots h then (r (b+n) (j-n)).eval z s else
      Gate.bin op (root (b.eval z s) h) (root (b.eval z s + slots h) h)) = _
  simp only [nodeGate]
  split
  · exact hl b j ‹_›
  · split
    · exact hr (b+n) (j-n) (by change j.eval z s - slots h < slots h; omega)
    · rfl

def lanes (h : Nat) (t : Expr v → Cell v) (b j : Expr v) : GateExpr v :=
  let n := Expr.lit (v := v) (slots h)
  t (j/n) (b+j/n*n) (j%n)

theorem eval_lanes {w h : Nat} {f : Words.Word} {src : Bus} {b j : Expr v}
    {t : Expr v → Cell v}
    (ht : ∀ i : Expr v, i.eval z s < w → Renders z s h (t i) (slot src h (f (i.eval z s))))
    (hj : j.eval z s < (patches w h f src (b.eval z s)).size) :
    (lanes h t b j).eval z s = (patches w h f src (b.eval z s)).gate (j.eval z s) := by
  let n := Expr.lit (v := v) (slots h)
  have hi : j.eval z s / slots h < w := (Nat.div_lt_iff_lt_mul (slots_pos h)).mpr hj
  exact ht (j/n) hi (b+j/n*n) (j%n) (Nat.mod_lt _ (slots_pos h))

def laneOut (h : Nat) (b bit : Expr v) : Expr v :=
  b + bit * .lit (slots h) + .lit (slots h - 1)

theorem eval_laneOut {w h : Nat} {f : Words.Word} {src : Bus} {b bit : Expr v} :
    (laneOut h b bit).eval z s = (patches w h f src (b.eval z s)).out (bit.eval z s) := rfl

/-- Single-slot lanes need neither division nor a test for padding. -/
theorem flat_gate (w : Nat) (f : Words.Word) (src : Bus) (b j : Nat) :
    (patches w 0 f src b).gate j = slot src 0 (f j) (b+j) 0 := by
  change slot src 0 (f (j/1)) (b+j/1*1) (j%1) = _
  rw [Nat.div_one, Nat.mul_one, Nat.mod_one]

theorem flat_out (w : Nat) (f : Words.Word) (src : Bus) (b bit : Nat) :
    (patches w 0 f src b).out bit = b+bit := by
  change b + bit * 1 + 0 = _
  rw [Nat.mul_one, Nat.add_zero]

#print axioms render_pin
#print axioms render_node
#print axioms eval_lanes
#print axioms eval_laneOut

end CCV.BuildCursor.Leaf
