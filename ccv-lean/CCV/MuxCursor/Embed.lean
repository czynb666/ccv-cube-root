import CCV.MuxCursor.Code

namespace CCV.MuxCursor.Embed
open Registers Replay IndexExpr TreeCursor

variable {n v : Nat}

/-- A saved branch flag precedes the active frame. The two cases may have
    different register counts, and never need to keep both frames alive. -/
def pad {α : Type} (v : Nat) (t zero : α) (x : Fin n → α) : Fin (v+1) → α :=
  Fin.cases t (fun j => if h : j.val < n then x ⟨j.val,h⟩ else zero)

def reg (h : n ≤ v) (j : Fin n) := (Fin.castLE h j).succ

theorem at_reg (h : n ≤ v) (t : Nat) (x : Bank n) (j : Fin n) :
    pad v t 0 x (reg h j) = x j := by
  change (if h : j.val < n then x ⟨j.val,h⟩ else 0) = x j
  rw [dite_eq_left j.isLt]

theorem small {t B : Nat} {x : Bank n} (ht : t < B) (hx : ∀ j, x j < B) :
    ∀ j, pad v t 0 x j < B := by
  intro j
  cases j using Fin.cases with
  | zero => exact ht
  | succ j =>
    change (if h : j.val < n then x ⟨j.val,h⟩ else 0) < B
    split
    · exact hx _
    · exact Nat.zero_lt_of_lt ht

theorem eval_pad (t z : Nat) (f : Fin n → Expr (v+1)) (x : Bank (v+1)) :
    (fun j => (pad v (.lit t) 0 f j).eval z x) = pad v t 0 (fun j => (f j).eval z x) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    change (if h : j.val < n then f ⟨j.val,h⟩ else 0).eval z x =
      (if h : j.val < n then (f ⟨j.val,h⟩).eval z x else 0)
    split <;> rfl

def gate (h : n ≤ v) : GateExpr n → GateExpr (v+1)
  | .lit c => .lit c
  | .inp i => .inp (i.rename (reg h))
  | .bin op l r => .bin op (l.rename (reg h)) (r.rename (reg h))
  | .branch i j l r => .branch (i.rename (reg h)) (j.rename (reg h)) (gate h l) (gate h r)

theorem eval_gate (h : n ≤ v) (g : GateExpr n) (z t : Nat) (x : Bank n) :
    (gate h g).eval z (pad v t 0 x) = g.eval z x := by
  have e (a : Expr n) := a.eval_rename (reg h) z x _ (at_reg h t x)
  induction g with
  | lit => rfl
  | inp => rw [gate, GateExpr.eval, e]; rfl
  | bin => rw [gate, GateExpr.eval, e, e]; rfl
  | branch i j l r il ir => rw [gate, GateExpr.eval, e, e, il, ir]; rfl

def body (h : n ≤ v) (t : Nat) (a : Loop n) : Loop (v+1) where
  key := 0
  load := pad v (.lit t) 0 (fun j => (a.load j).subst (fun u => if u = a.key then .var 0 else 0))
  test := a.test.rename (reg h)
  step := pad v (.lit t) 0 (fun j => (a.step j).rename (reg h))
  emit := gate h a.emit

theorem initial (h : n ≤ v) (t : Nat) (a : Loop n) (z i : Nat) :
    (body h t a).initial z i = pad v t 0 (a.initial z i) := by
  unfold Loop.initial body
  rw [eval_pad]
  apply congrArg (pad v t 0)
  funext j
  rw [Expr.eval_subst]
  apply congrArg (fun x => (a.load j).eval z x)
  funext u
  unfold start put
  by_cases hu : u = a.key
  · rw [ite_eq_left hu, ite_eq_left hu]; rfl
  · rw [ite_eq_right hu, ite_eq_right hu]; rfl

theorem advance (h : n ≤ v) (t : Nat) (a : Loop n) (z : Nat) (x : Bank n) :
    (body h t a).advance z (pad v t 0 x) = pad v t 0 (a.advance z x) := by
  unfold Loop.advance body
  rw [eval_pad]
  exact congrArg (pad v t 0) (funext fun j => (a.step j).eval_rename (reg h) z x _ (at_reg h t x))

variable {a : Loop n} {b : Loop (v+1)} {z t r R : Nat} {g : Gate} {x : Bank n}

theorem simulate (h : n ≤ v) (hr : r ≤ R) (ht : t < (z+2)^R)
    (test : ∀ y : Bank (v+1), y 0 = t → b.test.eval z y = (body h t a).test.eval z y)
    (step : ∀ y : Bank (v+1), y 0 = t → b.advance z y = (body h t a).advance z y)
    (emit : ∀ y : Bank (v+1), y 0 = t → b.emit.eval z y = (body h t a).emit.eval z y)
    (ok : a.Returns r z g x) : b.Returns R z g (pad v t 0 x) := by
  have fit {u : Bank n} (hu : ∀ j, u j < (z+2)^r) : ∀ j, pad v t 0 u j < (z+2)^R :=
    small ht (fun j => Nat.lt_of_lt_of_le (hu j) (Nat.pow_le_pow_right (by omega) hr))
  have probe (u : Bank n) : b.test.eval z (pad v t 0 u) = a.test.eval z u :=
    (test _ rfl).trans (a.test.eval_rename (reg h) z u _ (at_reg h t u))
  induction ok with
  | @done u hu stop answer =>
    exact .done (fit hu) ((probe u).trans stop)
      ((emit _ rfl).trans ((eval_gate h a.emit z t u).trans answer))
  | @more u hu go _ ih =>
    refine .more (fit hu) (by rwa [probe]) ?_
    rw [step _ rfl, advance]
    exact ih

#print axioms initial
#print axioms simulate

end CCV.MuxCursor.Embed
