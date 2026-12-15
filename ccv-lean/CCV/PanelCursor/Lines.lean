import CCV.PanelCursor.Base

namespace CCV.PanelCursor
open Registers IndexExpr RowCursor Encoding.Extra

variable {v d : Nat}

/-- Branch in the cursor, so each port predicate is still just one literal. -/
private def onEqual (a b : Expr v) (yes no : Term v) : Term v :=
  .iteLt a b no (.iteLt b a no yes)

private theorem eval_onEqual (a b : Expr v) (yes no : Term v) (z : Nat) (x : Bank v) :
    (onEqual a b yes no).eval z x =
      if a.eval z x = b.eval z x then yes.eval z x else no.eval z x := by
  simp only [onEqual, Term.eval]
  split
  · rw [ite_eq_right (by omega)]
  split
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega)]

private def onMember (a : Expr v) (yes no : Term v) : List (Expr v) → Term v
  | [] => no
  | b :: bs => onEqual a b yes (onMember a yes no bs)

private theorem eval_onMember (a : Expr v) (yes no : Term v) (ps : List (Expr v))
    (z : Nat) (x : Bank v) :
    (onMember a yes no ps).eval z x =
      if a.eval z x ∈ ps.map (Expr.eval z x) then yes.eval z x else no.eval z x := by
  induction ps with
  | nil => simp [onMember]
  | cons b bs ih =>
    rw [onMember, eval_onEqual, ih, List.map_cons]
    by_cases h : a.eval z x = b.eval z x <;> simp [h]

/- Enforce distinctness and the upper bound, with no ordering between operands. -/
private def orderedPorts (bound : Expr v) : List (Expr v) → Term v
  | [] => .lit true
  | a :: ps => .iteLt a bound (onMember a (.lit false) (orderedPorts bound ps) ps) (.lit false)

private theorem eval_orderedPorts (bound : Expr v) (ps : List (Expr v)) (z : Nat) (x : Bank v) :
    (orderedPorts bound ps).eval z x = .lit (decide ((ps.map (Expr.eval z x)).Nodup ∧
      ∀ p ∈ ps.map (Expr.eval z x), p < bound.eval z x)) := by
  induction ps with
  | nil => simp [orderedPorts, Term.eval]
  | cons a ps ih =>
    simp only [orderedPorts, Term.eval, eval_onMember, ih, List.map_cons, List.nodup_cons,
      List.forall_mem_cons]
    split
    · split <;> simp_all
    next h => simp only [h, false_and, and_false, decide_false]

private def separatePorts (ts : List (Expr v)) : List (Expr v) → Term v
  | [] => .lit true
  | a :: ps => onMember a (.lit false) (separatePorts ts ps) ts

private theorem eval_separatePorts (ts ps : List (Expr v)) (z : Nat) (x : Bank v) :
    (separatePorts ts ps).eval z x =
      .lit (decide (∀ p ∈ ps.map (Expr.eval z x), p ∉ ts.map (Expr.eval z x))) := by
  induction ps with
  | nil => simp [separatePorts, Term.eval]
  | cons a ps ih =>
    simp only [separatePorts, eval_onMember, Term.eval, ih, List.map_cons, List.forall_mem_cons]
    split <;> simp_all

private def portAt (u p : Expr v) : List (Expr v) → Term v
  | [] => .lit false
  | a :: ps => .iteLt u 1 (onEqual a p (.lit true) (.lit false)) (portAt (u-1) p ps)

private theorem eval_portAt (u p : Expr v) (ps : List (Expr v)) (z : Nat) (x : Bank v) :
    (portAt u p ps).eval z x =
      .lit (decide ((ps.map (Expr.eval z x))[u.eval z x]? = some (p.eval z x))) := by
  induction ps generalizing u with
  | nil => simp [portAt, Term.eval]
  | cons a ps ih =>
    rw [portAt, Term.eval, eval_onEqual, ih, List.map_cons, show (1 : Expr v).eval z x = 1 from rfl,
      show (u-1).eval z x = u.eval z x - 1 from rfl]
    cases u.eval z x with
    | zero => by_cases h : a.eval z x = p.eval z x <;> simp [h, Term.eval]
    | succ i => simp

private def underRecord (e : Expr v) : Expr (v+5) := e.wk.wk.wk.wk.wk

private theorem eval_underRecord (e : Expr v) (z : Nat) (x : Bank v) (r : Mixed.Record d) :
    (underRecord e).eval z (recordBank r x) = e.eval z x := by
  simp only [underRecord, Expr.eval_wk]
  rfl

/-- The dispatch also covers unused and out-of-alphabet header tags. -/
private def onPorts (m n N i : Expr v) (f : List (Expr (v+5)) → Term (v+5)) : Term v :=
  let tag : Expr (v+5) := .var 4
  let none := f []
  let one := f [.var 3]
  let two := f [.var 3, .var 2]
  header m n N i <|
    .iteLt tag 4 none <| .iteLt tag 7 one <| .iteLt tag 8 two <| .iteLt tag 11 none <|
    .iteLt tag 13 one <| .iteLt tag 15 two <| .iteLt tag 16 one none

private theorem eval_onPorts (m n N i : Expr v) (f : List (Expr (v+5)) → Term (v+5))
    (z : Nat) (x : Bank v) (g : List Nat → Words.Expr)
    (hf : ∀ (r : Mixed.Record (N.eval z x)) ps,
      (f ps).eval z (recordBank r x) = g (ps.map (Expr.eval z (recordBank r x)))) :
    (onPorts m n N i f).eval z x = Mixed.header (m.eval z x) (n.eval z x) (N.eval z x)
      (i.eval z x) (fun r => g (Mixed.portList r)) := by
  simp only [onPorts, eval_header]
  refine congrArg (Mixed.header _ _ _ _) (funext fun r => ?_)
  simp only [Term.eval, Expr.eval, hf, List.map_cons, List.map_nil, Mixed.portList,
    show recordBank r x 4 = r.tag from rfl, show recordBank r x 3 = r.p from rfl,
    show recordBank r x 2 = r.q from rfl]
  generalize r.tag = t
  match t with
  | 0 | 1 | 2 | 3 | 8 | 9 | 10 => rfl
  | 4 | 5 | 6 | 11 | 12 | 15 => rfl
  | 7 | 13 | 14 => rfl
  | _ + 16 => rfl

/-- The current ports cross one row-number binder and the earlier row's five fields. -/
private def priorRows (m n N i : Expr v) (ps : List (Expr v)) : Term v :=
  allFin n (.iteLt (.var 0) i.wk
    (onPorts m.wk n.wk N.wk (.var 0) fun ts =>
      separatePorts ts (ps.map fun a => underRecord a.wk))
    (.lit true))

private def priorExpr (m n N i : Nat) (ps : List Nat) : Words.Expr :=
  Mixed.allFin n fun j => if j.val < i then Mixed.header m n N j.val fun t =>
    .lit (decide (∀ p ∈ ps, p ∉ Mixed.portList t)) else .lit true

private theorem eval_priorRows (m n N i : Expr v) (ps : List (Expr v)) (z : Nat) (x : Bank v) :
    (priorRows m n N i ps).eval z x = priorExpr (m.eval z x) (n.eval z x) (N.eval z x)
      (i.eval z x) (ps.map (Expr.eval z x)) := by
  rw [priorRows, eval_allFin, priorExpr]
  refine congrArg (Mixed.allFin _) (funext fun j => ?_)
  rw [Term.eval, eval_onPorts (g := fun ts =>
    .lit (decide (∀ p ∈ ps.map (Expr.eval z x), p ∉ ts)))]
  · rw [m.eval_wk, n.eval_wk, N.eval_wk, i.eval_wk]
    rfl
  · intro r ts
    rw [eval_separatePorts, List.map_map]
    have h (a : Expr v) : (underRecord a.wk).eval z (recordBank r (push j.val x)) = a.eval z x :=
      (eval_underRecord ..).trans (a.eval_wk ..)
    simp only [Function.comp_def, h]

def lineRow (m n N i : Expr v) : Term v :=
  onPorts m n N i fun ps =>
    .and (orderedPorts (underRecord (2*i)) ps)
      (priorRows (underRecord m) (underRecord n) (underRecord N) (underRecord i) ps)

theorem eval_lineRow (m n N i : Expr v) (z : Nat) (x : Bank v) :
    (lineRow m n N i).eval z x = Mixed.lineRow (m.eval z x) (n.eval z x)
      (N.eval z x) (i.eval z x) := by
  unfold lineRow Mixed.lineRow
  apply eval_onPorts (g := fun ps => .and (.lit (decide (ps.Nodup ∧ ∀ p ∈ ps, p < 2*i.eval z x)))
    (priorExpr (m.eval z x) (n.eval z x) (N.eval z x) (i.eval z x) ps))
  intro r ps
  simp only [Term.eval, eval_orderedPorts, eval_priorRows, eval_underRecord]
  rfl

def wire (m n N i u p : Expr v) : Term v :=
  onPorts m n N i (portAt (underRecord u) (underRecord p))

theorem eval_wire (m n N i u p : Expr v) (z : Nat) (x : Bank v) :
    (wire m n N i u p).eval z x = Mixed.wire (m.eval z x) (n.eval z x) (N.eval z x)
      (i.eval z x) (u.eval z x) (p.eval z x) := by
  unfold wire Mixed.wire
  apply eval_onPorts (g := fun ps => .lit (decide (ps[u.eval z x]? = some (p.eval z x))))
  intro r ps
  rw [eval_portAt, eval_underRecord, eval_underRecord]

def relay (m n N i u : Expr v) (body : Term (v+1)) : Term v :=
  .any (2*n) (.and (wire m.wk n.wk N.wk i.wk u.wk (.var 0)) body)

theorem eval_relay (m n N i u : Expr v) (body : Term (v+1)) (z : Nat) (x : Bank v) :
    (relay m n N i u body).eval z x = Mixed.relay (m.eval z x) (n.eval z x) (N.eval z x)
      (i.eval z x) (u.eval z x) (fun p => body.eval z (push p x)) := by
  simp only [relay, Term.eval_any, Term.eval, eval_wire, Expr.eval_wk]
  rfl

def usedBit (m n N p : Expr v) : Term v :=
  .any n (onPorts m.wk n.wk N.wk (.var 0) (onMember (underRecord p.wk) (.lit true) (.lit false)))

theorem eval_usedBit (m n N p : Expr v) (z : Nat) (x : Bank v) :
    (usedBit m n N p).eval z x = MixedInput.usedBit (m.eval z x) (n.eval z x)
      (N.eval z x) (p.eval z x) := by
  rw [usedBit, Term.eval_any, MixedInput.usedBit]
  refine congrArg (Encoding.anyTree _) (funext fun i => ?_)
  rw [eval_onPorts (g := fun ps => .lit (decide (p.eval z x ∈ ps)))]
  · rw [m.eval_wk, n.eval_wk, N.eval_wk]
    rfl
  · intro r ps
    have hp : p.wk.eval z (push i x) = p.eval z x := p.eval_wk ..
    rw [eval_onMember, eval_underRecord, hp]
    split <;> simp_all only [Term.eval, decide_true, decide_false]

def sourceBit (m n N i : Expr v) : Term v :=
  let tag : Expr (v+5) := .var 4
  let p : Expr (v+5) := .var 3
  header m n N i <| onEqual tag 1 (.iteLt p (underRecord m) (.var p) (.lit false))
    (onEqual tag 3 (.lit true) (.lit false))

theorem eval_sourceBit (m n N i : Expr v) (z : Nat) (x : Bank v) :
    (sourceBit m n N i).eval z x = MixedInput.sourceBit (m.eval z x) (n.eval z x)
      (N.eval z x) (i.eval z x) := by
  simp only [sourceBit, eval_header, MixedInput.sourceBit]
  refine congrArg (Mixed.header _ _ _ _) (funext fun r => ?_)
  simp only [eval_onEqual, Term.eval, eval_underRecord]
  change (if r.tag = 1 then (if r.p < m.eval z x then Words.Expr.var r.p else .lit false)
    else if r.tag = 3 then .lit true else .lit false) = _
  by_cases h : r.tag = 1
  · simp [h]
  · by_cases h' : r.tag = 3 <;> simp [h, h']

#print axioms eval_lineRow
#print axioms eval_wire
#print axioms eval_relay
#print axioms eval_usedBit
#print axioms eval_sourceBit

end CCV.PanelCursor
