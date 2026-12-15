import CCV.Replay.GenFacts

namespace CCV.HistoryVerifier.Clock
open CCV.Replay

/- Free work cells form a unary stack. Offset each edit by one so that even
   an empty pop and a simultaneous pop/push need only a bounded local test. -/
private def charge : Gen.Edit → List Bool → Nat
  | .push _, _ => 2
  | .pop, _ :: _ => 0
  | _, _ => 1

private theorem charge_eq (e : Gen.Edit) (xs : List Bool) :
    xs.length + charge e xs = (e.apply xs).length + 1 := by
  cases e <;> cases xs <;> simp [Gen.Edit.apply, charge]

def debit (g : Gen) : g.Cfg → Nat
  | .stopped _ _ => 2
  | .active _ r q pc a b =>
    match g.table pc q r.head? a.head? b.head? with
    | .finish _ => 2
    | .go _ _ x y => charge x a + charge y b

private def spend : Nat → List Unit → Option (List Unit)
  | 0, r => some r
  | _ + 1, [] => none
  | n + 1, _ :: r => spend n r

/-- The argument to `spend` is at most four. Neither the old nor the new
    stack length is evaluated by this transition. -/
def adjust (g : Gen) (c : g.Cfg) (r : List Unit) : Option (List Unit) :=
  spend (debit g c) (() :: () :: r)

variable {g : Gen} {c d : g.Cfg} {r : List Unit} {U : Nat}

private theorem debit_eq (h : g.step c = some d) : g.cost c + debit g c = g.cost d + 2 := by
  cases c with
  | stopped => cases h
  | active p rest q pc a b =>
    cases e : g.table pc q rest.head? a.head? b.head? with
    | go k m x y =>
      simp only [Gen.step, e, Option.some.injEq] at h
      subst d
      have hx := charge_eq x a
      have hy := charge_eq y b
      simp only [Gen.cost, debit, e]; omega
    | finish t =>
      cases b <;> simp only [Gen.step, e, Option.some.injEq] at h <;> subst d <;>
        simp only [Gen.cost, Gen.stop, debit, e, List.length_nil, Nat.add_zero]

private theorem spend_spec (n : Nat) (r : List Unit) :
    match spend n r with
    | some s => n + s.length = r.length
    | none => r.length < n := by
  induction n generalizing r with
  | zero => simp [spend]
  | succ n ih =>
    cases r with
    | nil => simp [spend]
    | cons _ r =>
      have hh := ih r
      rw [spend, List.length_cons]
      cases he : spend n r <;> rw [he] at hh <;> simp only at hh ⊢ <;> omega

theorem adjust_spec (hs : g.step c = some d) (hr : g.cost c + r.length = U) :
    match adjust g c r with
    | some s => g.cost d + s.length = U
    | none => U < g.cost d := by
  have hd := debit_eq hs
  have h := spend_spec (debit g c) (() :: () :: r)
  unfold adjust
  cases he : spend (debit g c) (() :: () :: r) <;> rw [he] at h <;>
    simp only [List.length_cons] at h ⊢ <;> omega

theorem debit_le (g : Gen) (c : g.Cfg) : debit g c ≤ 4 := by
  have he (e : Gen.Edit) (a : List Bool) : charge e a ≤ 2 := by
    cases e <;> cases a <;> simp [charge]
  cases c with
  | stopped => exact (by decide : 2 ≤ 4)
  | active _ rest q pc a b =>
    rw [debit]
    cases g.table pc q rest.head? a.head? b.head? with
    | finish => exact (by decide : 2 ≤ 4)
    | go _ _ x y => exact Nat.add_le_add (he x a) (he y b)

#print axioms adjust_spec
#print axioms debit_le

end CCV.HistoryVerifier.Clock
