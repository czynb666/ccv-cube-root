import CCV.IndexExpr.Gate
import CCV.Sharing.Cursor
import CCV.Encoding.Compile

namespace CCV.TreeCursor.Twig
open Registers Replay Sharing IndexExpr

variable {v : Nat}

/-- A fixed expression fragment takes a dynamic slot count, base and index. -/
abbrev Code (v : Nat) := Expr v → Expr v → Expr v → GateExpr v

def Tracks (z : Nat) (x : Bank v) (src : Bus) (e : Words.Expr) (a : Code v) : Prop :=
  ∀ (cells base j : Expr v) {h : Nat}, cells.eval z x = slots h →
    (a cells base j).eval z x = slot src h e (base.eval z x) (j.eval z x)

def leaf (g : GateExpr v) : Code v := fun cells _ j =>
  let last := cells - 1
  .branch j last (.lit false) (.branch last j (.lit false) g)

def fork (op : Op) (l r : Code v) : Code v := fun cells base j =>
  let k := cells / 2
  .branch cells 2 (.lit false) <|
    .branch j k (l k base j) <|
      .branch j (k+k) (r k (base+k) (j-k))
        (.bin op (base+(k-1)) (base+k+(k-1)))

variable {z : Nat} {x : Bank v} {src : Bus} {e : Words.Expr}

theorem Tracks.leaf {g : GateExpr v} (he : Cursor.view src e = .leaf (g.eval z x)) :
    Tracks z x src e (leaf g) := by
  intro cells base j h hc
  rw [← Cursor.walk_slot]
  have pad : (Twig.leaf g cells base j).eval z x = padGate h (g.eval z x) (j.eval z x) := by
    change (if j.eval z x < cells.eval z x - 1 then Gate.lit false else
      if cells.eval z x - 1 < j.eval z x then Gate.lit false else g.eval z x) = _
    rw [hc, padGate]
    rcases Nat.lt_trichotomy (j.eval z x) (slots h - 1) with lt | eq | gt
    · rw [ite_eq_left lt, ite_eq_right (Nat.ne_of_lt lt)]
    · simp only [eq, Nat.lt_irrefl, ite_false, ite_true]
    · rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt gt)), ite_eq_left gt,
        ite_eq_right (Nat.ne_of_gt gt)]
  rw [pad]
  cases h <;> rw [Cursor.walk, he] <;> rfl

theorem Tracks.fork {l r : Code v} {L R : Words.Expr} {op : Op}
    (he : Cursor.view src e = .fork op L R)
    (hl : Tracks z x src L l) (hr : Tracks z x src R r) :
    Tracks z x src e (fork op l r) := by
  intro cells base j h hc
  rw [← Cursor.walk_slot]
  cases h with
  | zero =>
    rw [Cursor.walk, he, Twig.fork, GateExpr.eval, ite_eq_left (by rw [hc]; exact Nat.lt_succ_self 1)]
    rfl
  | succ h =>
    let k := cells / 2
    have hk : k.eval z x = slots h := by
      change cells.eval z x / 2 = slots h
      rw [hc, slots_step]
      omega
    have big : ¬cells.eval z x < 2 := by
      rw [hc, slots_step]
      have := slots_pos h
      omega
    rw [Cursor.walk, he]
    change (if cells.eval z x < 2 then Gate.lit false else
      if j.eval z x < k.eval z x then (l k base j).eval z x else
      if j.eval z x < k.eval z x + k.eval z x then (r k (base+k) (j-k)).eval z x else
      Gate.bin op (base.eval z x + (k.eval z x - 1))
        (base.eval z x + k.eval z x + (k.eval z x - 1))) = _
    rw [ite_eq_right big, hl k base j hk, hr k (base+k) (j-k) hk]
    have eb : (base+k).eval z x = base.eval z x + slots h := congrArg (base.eval z x + ·) hk
    have ej : (j-k).eval z x = j.eval z x - slots h := congrArg (j.eval z x - ·) hk
    simp only [eb, ej, hk, Cursor.walk_slot, root]

def clipped (cut i pin : Expr v) : Code v :=
  leaf (.branch i cut (.bin .and pin pin) (.lit false))

theorem tracks_clipped (cut i pin : Expr v) (hp : pin.eval z x = src (i.eval z x)) :
    Tracks z x src (Encoding.Circuit.clip (cut.eval z x) (.var (i.eval z x)))
      (clipped cut i pin) := by
  apply Tracks.leaf
  rw [Encoding.Circuit.clip, GateExpr.eval]
  split <;> simp only [Cursor.view, GateExpr.eval, hp]

/-- The slot count here is for the full layout, not the current subtree. -/
def wire (inputs full i : Expr v) : Expr v :=
  .iteLt i inputs i (inputs + ((i-inputs+1)*full - 1))

theorem eval_wire (inputs full i : Expr v) (z : Nat) (x : Bank v) (a : Layers)
    (hi : inputs.eval z x = a.inputs) (hf : full.eval z x = slots a.height) :
    (wire inputs full i).eval z x = a.wire a.inputs id (i.eval z x) := by
  change (if i.eval z x < inputs.eval z x then i.eval z x else
    inputs.eval z x + ((i.eval z x - inputs.eval z x + 1) * full.eval z x - 1)) = _
  rw [hi, hf, Layers.wire, Nat.succ_mul, Nat.add_sub_assoc (slots_pos _), ← Nat.add_assoc]
  rfl

def readVar (inputs full cut i : Expr v) : Code v := clipped cut i (wire inputs full i)

theorem tracks_readVar (inputs full cut i : Expr v) (z : Nat) (x : Bank v) (a : Layers)
    (hi : inputs.eval z x = a.inputs) (hf : full.eval z x = slots a.height) :
    Tracks z x (a.wire a.inputs id) (Encoding.Circuit.clip (cut.eval z x) (.var (i.eval z x)))
      (readVar inputs full cut i) :=
  tracks_clipped _ _ _ (eval_wire inputs full i z x a hi hf)

def andVars (inputs full cut i k : Expr v) : Code v :=
  fork .and (readVar inputs full cut i) (readVar inputs full cut k)

theorem eval_andVars (inputs full cut i k cells base j : Expr v) (z : Nat) (x : Bank v)
    (a : Layers) (hi : inputs.eval z x = a.inputs) (hf : full.eval z x = slots a.height)
    {h : Nat} (hc : cells.eval z x = slots h) :
    (andVars inputs full cut i k cells base j).eval z x = slot (a.wire a.inputs id) h
      (Encoding.Circuit.clip (cut.eval z x) (.and (.var (i.eval z x)) (.var (k.eval z x))))
      (base.eval z x) (j.eval z x) :=
  Tracks.fork (e := Encoding.Circuit.clip (cut.eval z x)
    (.and (.var (i.eval z x)) (.var (k.eval z x)))) (op := .and) rfl
    (tracks_readVar inputs full cut i z x a hi hf) (tracks_readVar inputs full cut k z x a hi hf)
    cells base j hc

#print axioms Tracks.leaf
#print axioms Tracks.fork
#print axioms tracks_clipped
#print axioms eval_wire
#print axioms eval_andVars

end CCV.TreeCursor.Twig
