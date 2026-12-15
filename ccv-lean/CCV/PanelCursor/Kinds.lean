import CCV.PanelCursor.Base

namespace CCV.PanelCursor
open Registers IndexExpr RowCursor Encoding.Extra

variable {v d : Nat}

private def readGate {N : Nat} (r : Mixed.Record N) : Model.Gate N :=
  if r.tag = 12 then .perm id r.p else r.parse.getD .pad

/-- The part of a header needed for aliasing and type checking. -/
private structure PortShape where
  copy : Bool := false
  first : Option Model.Kind := none
  second : Option Model.Kind := none
  arity : Nat := 0
  expected : Option Model.Kind := none

private structure Agrees {N : Nat} (s : PortShape) (p q : Nat) (g : Model.Gate N) : Prop where
  source : (if s.copy then some p else none) = MixedInput.copyRef 0 g
  outputs : (s.first, s.second) = g.outputs (fun _ => none)
  expected : s.expected = g.expected
  refs : g.refs = List.ofFn (n := s.arity) fun j => if j.val < 1 then p else q

/-- Tags 10, 14 and 15 can fail to parse. Tag 12 always uses the identity
    permutation here; checking the image table is a separate test. -/
private def selectShape (tag a b N : Expr v) (f : PortShape → Term v) : Term v :=
  let pad := f {}
  let load := f { first := some .plane }
  .iteLt tag 1 pad <|
  .iteLt tag 4 (f { first := some .bit }) <|
  .iteLt tag 5 (f { arity := 1 }) <|
  .iteLt tag 6 (f { arity := 1, copy := true }) <|
  .iteLt tag 7 (f { first := some .bit, arity := 1, expected := some .bit }) <|
  .iteLt tag 8 (f { first := some .bit, second := some .bit, arity := 2, expected := some .bit }) <|
  .iteLt tag 10 load <|
  .iteLt tag 11 (.iteLt a N load pad) <|
  .iteLt tag 13 (f { first := some .plane, arity := 1, expected := some .plane }) <|
  .iteLt tag 14 (f {
    first := some .plane, second := some .plane, arity := 2, expected := some .plane }) <|
  .iteLt tag 15 (.iteLt a N (.iteLt b N
    (f { first := some .plane, arity := 2, expected := some .bit }) pad) pad) <|
  .iteLt tag 16 (.iteLt a N (f {
    first := some .bit, second := some .bit, arity := 1, expected := some .plane }) pad) pad

private theorem eval_selectShape (tag a b N : Expr v) (f : PortShape → Term v)
    (z : Nat) (x : Bank v) (r : Mixed.Record d) (hN : N.eval z x = d)
    (ht : tag.eval z x = r.tag) (ha : a.eval z x = r.a) (hb : b.eval z x = r.b)
    (F : Model.Gate d → Words.Expr)
    (hf : ∀ s g, Agrees s r.p r.q g → (f s).eval z x = F g) :
    (selectShape tag a b N f).eval z x = F (readGate r) := by
  simp only [selectShape, Term.eval, ht, ha, hb, hN]
  rcases r with ⟨t,p,q,i,j,u⟩
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t
  all_goals try (refine hf _ _ ?_; exact ⟨rfl, rfl, rfl, rfl⟩)
  all_goals
    by_cases hi : i < d <;> by_cases hj : j < d <;>
      simp [readGate, Mixed.Record.parse, hi, hj] <;>
      refine hf _ _ ?_ <;> exact ⟨rfl, rfl, rfl, rfl⟩

private def byShape (m n N i : Expr v) (f : PortShape → Term (v+5)) : Term v :=
  header m n N i (selectShape (.var 4) (.var 1) (.var 0) N.wk.wk.wk.wk.wk f)

private theorem eval_byShape (m n N i : Expr v) (f : PortShape → Term (v+5))
    (z : Nat) (x : Bank v) (F : Model.Gate (N.eval z x) → Words.Expr)
    (hf : ∀ (r : Mixed.Record (N.eval z x)) s g, Agrees s r.p r.q g →
      (f s).eval z (recordBank r x) = F g) :
    (byShape m n N i f).eval z x = Mixed.header (m.eval z x) (n.eval z x) (N.eval z x)
      (i.eval z x) (fun r => F (readGate r)) := by
  rw [byShape, eval_header]
  refine congrArg (Mixed.header _ _ _ _) (funext fun r => ?_)
  refine eval_selectShape _ _ _ _ _ _ _ r ?_ rfl rfl rfl F (hf r)
  simp only [Expr.eval_wk]
  rfl

private def samePort (p q : Expr v) : Term v :=
  .iteLt p q (.lit false) (.iteLt q p (.lit false) (.lit true))

private theorem eval_samePort (p q : Expr v) (z : Nat) (x : Bank v) :
    (samePort p q).eval z x = .lit (decide (p.eval z x = q.eval z x)) := by
  simp only [samePort, Term.eval]
  split
  · rw [decide_eq_false (by omega)]
  split
  · rw [decide_eq_false (by omega)]
  · rw [decide_eq_true (by omega)]

private def follow (s : PortShape) (p u : Expr v) : Expr v :=
  .iteLt (p % 2) 1 (if s.copy then u else p) p

private theorem eval_follow (s : PortShape) (p u : Expr v) (z : Nat) (x : Bank v)
    (g : Model.Gate d) (h : (if s.copy then some (u.eval z x) else none) = MixedInput.copyRef 0 g) :
    (follow s p u).eval z x = (MixedInput.copyRef (p.eval z x) g).getD (p.eval z x) := by
  have he : MixedInput.copyRef (p.eval z x) g =
      if p.eval z x % 2 = 0 then MixedInput.copyRef 0 g else none := by
    cases g <;> simp [MixedInput.copyRef]
  change (if p.eval z x % 2 < 1 then (if s.copy then u else p).eval z x else p.eval z x) = _
  simp only [Nat.lt_one_iff, he, ← h]
  split <;> cases s.copy <;> rfl

/-- Only the even slot of a copy forwards the pointer. -/
def seed (m n N p q : Expr v) : Term v :=
  byShape m n N (p / 2) fun s =>
    samePort (follow s p.wk.wk.wk.wk.wk (.var 3)) q.wk.wk.wk.wk.wk

theorem eval_seed (m n N p q : Expr v) (z : Nat) (x : Bank v) :
    (seed m n N p q).eval z x = MixedInput.seed (m.eval z x) (n.eval z x) (N.eval z x)
      (p.eval z x) (q.eval z x) := by
  unfold seed
  refine eval_byShape m n N (p / 2) _ z x (fun g => .lit
    (decide ((MixedInput.copyRef (p.eval z x) g).getD (p.eval z x) = q.eval z x))) ?_
  intro r s g h
  rw [eval_samePort, eval_follow _ _ _ _ _ g h.source]
  simp only [Expr.eval_wk]
  rfl

private def directBit (m n N q : Expr v) (k : Model.Kind) : Term v :=
  byShape m n N (q / 2) fun s =>
    .iteLt (q.wk.wk.wk.wk.wk % 2) 1 (.lit (decide (s.first = some k)))
      (.lit (decide (s.second = some k)))

private def directTree (m n N q : Nat) (k : Model.Kind) : Words.Expr :=
  Mixed.header m n N (q / 2) fun r => .lit (decide (MixedInput.directKind q (readGate r) = some k))

private theorem eval_directBit (m n N q : Expr v) (k : Model.Kind) (z : Nat) (x : Bank v) :
    (directBit m n N q k).eval z x = directTree (m.eval z x) (n.eval z x) (N.eval z x)
      (q.eval z x) k := by
  unfold directBit
  refine eval_byShape m n N (q / 2) _ z x
    (fun g => .lit (decide (MixedInput.directKind (q.eval z x) g = some k))) ?_
  intro r s g h
  change (if q.wk.wk.wk.wk.wk.eval z (recordBank r x) % 2 < 1 then _ else _) = _
  simp only [Nat.lt_one_iff, MixedInput.directKind, ← h.outputs, Expr.eval_wk, Term.eval]
  change (if q.eval z x % 2 = 0 then _ else _) = _
  split <;> rfl

def kindBit (m n N t p : Expr v) (k : Model.Kind) : Term v :=
  .any (2*n) (.and (prev m.wk n.wk N.wk t.wk p.wk (.var 0))
    (directBit m.wk n.wk N.wk (.var 0) k))

theorem eval_kindBit (m n N t p : Expr v) (k : Model.Kind) (z : Nat) (x : Bank v) :
    (kindBit m n N t p k).eval z x = MixedInput.kindBit (m.eval z x) (n.eval z x) (N.eval z x)
      (MixedInput.prev (m.eval z x) (n.eval z x) (N.eval z x) (t.eval z x)) (p.eval z x) k := by
  simp only [kindBit, Term.eval_any, Term.eval, eval_prev, eval_directBit, Expr.eval_wk]
  rfl

private def checkPort (m n N t p : Expr v) : Option Model.Kind → Term v
  | none => .or (kindBit m n N t p .bit) (kindBit m n N t p .plane)
  | some k => kindBit m n N t p k

private def portTree (f : Model.Kind → Words.Expr) : Option Model.Kind → Words.Expr
  | none => .or (f .bit) (f .plane)
  | some k => f k

private theorem eval_checkPort (m n N t p : Expr v) (e : Option Model.Kind) (z : Nat) (x : Bank v) :
    (checkPort m n N t p e).eval z x = portTree (MixedInput.kindBit
      (m.eval z x) (n.eval z x) (N.eval z x)
      (MixedInput.prev (m.eval z x) (n.eval z x) (N.eval z x) (t.eval z x)) (p.eval z x)) e := by
  cases e <;> simp only [checkPort, Term.eval, eval_kindBit, portTree]

private def slotsRow (m n N t i : Expr v) : Term v :=
  byShape m n N i fun s =>
    -- Binding the reference index at zero shifts the header's p and q to 4 and 3.
    let p : Expr (v+6) := .iteLt (.var 0) 1 (.var 4) (.var 3)
    allFin (.lit s.arity) (checkPort m.wk.wk.wk.wk.wk.wk n.wk.wk.wk.wk.wk.wk
      N.wk.wk.wk.wk.wk.wk t.wk.wk.wk.wk.wk.wk p s.expected)

private def refsTree (f : Nat → Model.Kind → Words.Expr) (g : Model.Gate d) : Words.Expr :=
  Mixed.allFin g.refs.length fun j => portTree (f g.refs[j.val]) g.expected

private def slotsRowTree (m n N t i : Nat) : Words.Expr :=
  Mixed.header m n N i fun r => refsTree (MixedInput.kindBit m n N (MixedInput.prev m n N t))
    (readGate r)

private theorem eval_slotsRow (m n N t i : Expr v) (z : Nat) (x : Bank v) :
    (slotsRow m n N t i).eval z x = slotsRowTree (m.eval z x) (n.eval z x) (N.eval z x)
      (t.eval z x) (i.eval z x) := by
  unfold slotsRow
  refine eval_byShape m n N i _ z x (refsTree (MixedInput.kindBit (m.eval z x) (n.eval z x)
    (N.eval z x) (MixedInput.prev (m.eval z x) (n.eval z x) (N.eval z x) (t.eval z x)))) ?_
  intro r s g h
  simp only [eval_allFin, eval_checkPort, Expr.eval_wk, Expr.eval, refsTree, ← h.expected, h.refs,
    Mixed.allFin, List.length_ofFn, List.getElem_ofFn]
  rfl

def slotsTest (m n N t : Expr v) : Term v :=
  allFin n (slotsRow m.wk n.wk N.wk t.wk (.var 0))

theorem eval_slotsTest (m n N t : Expr v) (z : Nat) (x : Bank v) :
    (slotsTest m n N t).eval z x = MixedInput.slotsTest (m.eval z x) (n.eval z x) (N.eval z x)
      (MixedInput.prev (m.eval z x) (n.eval z x) (N.eval z x) (t.eval z x)) := by
  simp only [slotsTest, eval_allFin, eval_slotsRow, Expr.eval_wk]
  rfl

#print axioms eval_seed
#print axioms eval_kindBit
#print axioms eval_slotsTest

end CCV.PanelCursor
