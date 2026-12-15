import CCV.MixedDigits.ControlBit

namespace CCV.MixedDigits.Control
open Registers IndexExpr MixedStatic
open MixedSchedule (pad variables)
open MixedInput (inputs)

/-- Variable parameters of one local branch. The operand slots can also hold
    atom numbers or the two images in the permutation representative. -/
structure Frame (k : Nat) where
  P : Nat
  p : Nat
  r : Nat
  a : Nat
  b : Nat
  i : Fin (k+1)
  c : Nat

inductive Key where
  | order | row | coord | column | probe | parents | scalar | sign
  | same | coordKind | free | high | low | image
  deriving Repr

variable {k v d L : Nat}

namespace Frame

def order (x : Frame k) := x.p / (pad x.P * (k+1))
def coord (x : Frame k) := x.p % (pad x.P * (k+1)) % (k+1)
def column (x : Frame k) := x.r % (k+1)

def hit (x : Frame k) (a : Nat) :=
  let u := MixedTensor.start (pad x.P) k x.order a
  if u ≤ x.r ∧ x.r < u + (k+1) then 1 else 0

def read (x : Frame k) : Key → Nat
  | .order => x.order
  | .row => rowIndex x.P k x.p
  | .coord => x.coord
  | .column => x.column
  | .probe => ((Field.A x.r).probe k).val
  | .parents => x.hit x.a + 2 * x.hit x.b
  | .scalar => if x.column = 0 then 1 else 0
  | .sign => if x.column = 0 then 0 else if x.i = Fin.last k then 2
      else if x.i = (Field.A x.r).probe k then 1 else 0
  | .same => if x.i.val = x.a then 1 else 0
  | .coordKind => if x.c = 0 then 0 else if x.c < k+1 then 1 else 2
  | .free => x.c - 1
  | .high => if x.coord = 0 then (if x.order = 0 then 1 else 0) else 0
  | .low => if x.coord = 0 then (if (x.order+1)%2 = 0 then 1 else 2) else 0
  | .image => if x.i = (Field.A x.r).probe k then x.a else if x.i = Fin.last k then x.b else 0

def args (x : Frame k) (tag : Nat) : Bank 9 :=
  push tag (push x.P (push k (push x.p (push x.r (push x.a (push x.b
    (push x.i.val (push x.c empty))))))))

/-- Shape restrictions for charged table lanes. `c = k+1` is included as
    the first out-of-range request; the open code handles larger values too. -/
structure InTable (x : Frame k) : Prop where
  nonempty : 0 < x.P
  p : x.p < variables x.P (k+1)
  r : x.r < variables x.P (k+1)
  a : x.a < pad x.P
  b : x.b < pad x.P
  c : x.c ≤ k+1

theorem InTable.short {x : Frame k} (h : x.InTable) (m : Nat) (j : Nat)
    (hj : j < (inputs m x.P (k+1)+2)^24) :
    Short 24 (inputs m x.P (k+1)) (x.args j) := by
  let L := inputs m x.P (k+1)
  obtain ⟨hs, _, hb⟩ := MixedSchedule.Bounds.nonempty m (k+1) h.nonempty
  have hs' : m + x.P + (k+1) ≤ L := hs
  have base : L+2 ≤ (L+2)^24 := Nat.le_self_pow (by decide) _
  have hv : variables x.P (k+1) + 2 ≤ (L+2)^24 := hb.vars.poly
  have hw : pad x.P + 2 ≤ (L+2)^24 :=
    Nat.le_trans hb.rows.poly (Nat.pow_le_pow_right (by omega) (by decide))
  have ⟨_,hp,hr,ha,hb',hc⟩ := h
  unfold args
  apply Short.push _ hj
  change Short 24 L _
  repeat' first | exact short_empty _ _ | apply Short.push _ (by omega)

end Frame

def eqE (a b yes no : Expr v) : Expr v := .iteLt a b no (.iteLt b a no yes)

theorem eval_eqE (a b yes no : Expr v) (L : Nat) (s : Bank v) :
    (eqE a b yes no).eval L s =
      if a.eval L s = b.eval L s then yes.eval L s else no.eval L s := by
  simp only [eqE, Expr.eval]
  repeat' split
  all_goals first | rfl | omega

namespace ShortCode

def width (P : Expr v) : Expr v := .iteLt (17*P) 1 1 (17*P)

theorem eval_width (P : Expr v) (L : Nat) (s : Bank v) :
    (width P).eval L s = pad (P.eval L s) := by
  change (if 17 * P.eval L s < 1 then 1 else 17 * P.eval L s) = max 1 (17 * P.eval L s)
  split <;> omega

def hit (w n t a r : Expr v) : Expr v :=
  let u := t * (w*n) + a*n
  .iteLt r u 0 (.iteLt r (u+n) 1 0)

theorem eval_hit (w n t a r : Expr v) (L : Nat) (s : Bank v) :
    (hit w n t a r).eval L s =
      let u := t.eval L s * (w.eval L s * n.eval L s) + a.eval L s * n.eval L s
      if u ≤ r.eval L s ∧ r.eval L s < u+n.eval L s then 1 else 0 := by
  let u := t.eval L s * (w.eval L s * n.eval L s) + a.eval L s * n.eval L s
  change (if r.eval L s < u then 0 else if r.eval L s < u+n.eval L s then 1 else 0) = _
  dsimp only [u]
  repeat' split
  all_goals first | rfl | omega

def w : Expr 9 := width (.var 1)
def n : Expr 9 := .var 2 + 1
def order : Expr 9 := .var 3 / (w*n)
def coord : Expr 9 := .var 3 % (w*n) % n
def column : Expr 9 := .var 4 % n
def probe : Expr 9 := column - 1

def term : Key → Expr 9
  | .order => order
  | .row => .var 3 % (w*n) / n
  | .coord => coord
  | .column => column
  | .probe => probe
  | .parents => hit w n order (.var 5) (.var 4) + 2 * hit w n order (.var 6) (.var 4)
  | .scalar => .iteLt column 1 1 0
  | .sign => .iteLt column 1 0 (eqE (.var 7) (.var 2) 2 (eqE (.var 7) probe 1 0))
  | .same => eqE (.var 7) (.var 5) 1 0
  | .coordKind => .iteLt (.var 8) 1 0 (.iteLt (.var 8) n 1 2)
  | .free => .var 8 - 1
  | .high => .iteLt coord 1 (.iteLt order 1 1 0) 0
  | .low => .iteLt coord 1 (.iteLt ((order+1)%2) 1 1 2) 0
  | .image => eqE (.var 7) probe (.var 5) (eqE (.var 7) (.var 2) (.var 6) 0)

variable (x : Frame k) (tag L : Nat)

theorem eval_w : w.eval L (x.args tag) = pad x.P := eval_width (.var 1) L (x.args tag)

theorem eval_order : order.eval L (x.args tag) = x.order := by
  change x.p / (w.eval L (x.args tag)*(k+1)) = _
  rw [eval_w]; rfl

theorem eval_coord : coord.eval L (x.args tag) = x.coord := by
  change x.p % (w.eval L (x.args tag)*(k+1)) % (k+1) = _
  rw [eval_w]; rfl

theorem eval_term (q : Key) : (term q).eval L (x.args tag) = x.read q := by
  let s := x.args tag
  cases q with
  | order => exact eval_order ..
  | coord => exact eval_coord ..
  | row =>
    change x.p % (w.eval L (x.args tag)*(k+1)) / (k+1) = _
    rw [eval_w]; rfl
  | column | probe | free => rfl
  | parents =>
    change (hit w n order (.var 5) (.var 4)).eval L s +
      2 * (hit w n order (.var 6) (.var 4)).eval L s = _
    rw [eval_hit, eval_hit, eval_w, eval_order]; rfl
  | scalar =>
    change (if x.column < 1 then 1 else 0) = _
    simp only [Nat.lt_one_iff, Frame.read]
  | sign =>
    rw [term, Expr.eval, eval_eqE, eval_eqE, Frame.read]
    simp only [Fin.ext_iff]
    change (if x.column < 1 then 0 else _) = _
    simp only [Nat.lt_one_iff]
    rfl
  | same => rw [term, eval_eqE]; rfl
  | coordKind =>
    change (if x.c < 1 then 0 else if x.c < k+1 then 1 else 2) = _
    simp only [Nat.lt_one_iff, Frame.read]
  | high =>
    change (if coord.eval L s < 1 then (if order.eval L s < 1 then 1 else 0) else 0) = _
    rw [eval_coord, eval_order]
    simp only [Nat.lt_one_iff, Frame.read]
  | low =>
    change (if coord.eval L s < 1 then (if (order.eval L s+1)%2 < 1 then 1 else 2) else 0) = _
    rw [eval_coord, eval_order]
    simp only [Nat.lt_one_iff, Frame.read]
  | image =>
    rw [term, eval_eqE, eval_eqE, Frame.read]
    simp only [Fin.ext_iff]
    rfl

private def select (j : Nat) : List Key → Expr 9
  | [] => 0
  | q :: qs => .iteLt (.var 0) (.lit j) (term q) (select (j+1) qs)

/-- One and the same program for every opcode, shape, candidate and stage. -/
def program := select 1 [.order,.row,.coord,.column,.probe,.parents,.scalar,.sign,
  .same,.coordKind,.free,.high,.low,.image]

theorem eval_program (q : Key) : program.eval L (x.args q.ctorIdx) = x.read q := by
  rw [← eval_term x q.ctorIdx L q]
  cases q <;> rfl

end ShortCode

theorem control_exec (x : Frame k) (q : Key) (hs : Short d L (x.args q.ctorIdx)) :
    Computes d ShortCode.program L (x.args q.ctorIdx) (x.read q) := by
  rw [← ShortCode.eval_program x L q]
  exact computes _ hs

theorem control_table (x : Frame k) (h : x.InTable) (m : Nat) (q : Key) :
    Computes 24 ShortCode.program (inputs m x.P (k+1)) (x.args q.ctorIdx) (x.read q) := by
  have ht : q.ctorIdx < 2^24 := by cases q <;> decide
  exact control_exec _ _ (h.short m _ (Nat.lt_of_lt_of_le ht (Nat.pow_le_pow_left (by omega) _)))

#print axioms ShortCode.eval_program
#print axioms control_exec
#print axioms control_table

end CCV.MixedDigits.Control
