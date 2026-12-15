import CCV.RowCursor.Term

namespace CCV.RowCursor.Count
open Registers IndexExpr
open Words (CarryMap)

variable {v : Nat}

/-- Interval width, start, active length, bit column, output selector. -/
def frame {α : Type} (s a n i p : α) (j : Fin 5) : α :=
  match j.val with
  | 0 => s
  | 1 => a
  | 2 => n
  | 3 => i
  | _ => p

theorem eval_frame (z : Nat) (x : Bank v) (s a n i p : Expr v) :
    (fun j => (frame s a n i p j).eval z x) =
      frame (s.eval z x) (a.eval z x) (n.eval z x) (i.eval z x) (p.eval z x) := by
  funext j
  unfold frame
  split <;> rfl

def call (s a n i p : Expr 5) : Rule 5 := .again (frame s a n i p)

theorem eval_call (z cap : Nat) (out : Nat → Words.Expr) (go : Bank 5 → Words.Expr)
    (x : Bank 5) (s a n i p : Expr 5) (hs : s.eval z x ≤ cap) (ha : a.eval z x ≤ cap)
    (hn : n.eval z x ≤ cap) (hi : i.eval z x ≤ cap) (hp : p.eval z x ≤ cap) :
    (call s a n i p).eval z cap out go x =
      go (frame (s.eval z x) (a.eval z x) (n.eval z x) (i.eval z x) (p.eval z x)) := by
  rw [call, Rule.eval]
  refine congrArg go (funext fun j => ?_)
  unfold frame
  split <;> apply Nat.min_eq_right <;> assumption

private def carryLeaf (test : Bool) (a n p : Expr 5) : Rule 5 :=
  let l : Rule 5 := .out (2*a)
  let y : Rule 5 := .out (2*a+1)
  let r := if test then Rule.not y else y
  .iteLt a n (.iteLt p 1 (.and l r) (.xor l r)) (.iteLt p 1 (.lit false) (.lit true))

private def carryJoin (s a n p : Expr 5) : Rule 5 :=
  let lo := call (s/2) a n 0
  let hi := call (s/2) (a+s/2) n 0
  .iteLt p 1 (.or (hi 0) (.and (hi 1) (lo 0))) (.and (hi 1) (lo 1))

/-- Selectors 0 and 1 are the two fields of a carry map. The entry selector
    2 feeds the map, so there is just one copy of the operand template. -/
private def carryRule (test : Bool) : Rule 5 :=
  let s : Expr 5 := .var 0
  let a : Expr 5 := .var 1
  let n : Expr 5 := .var 2
  let p : Expr 5 := .var 4
  let feed : Rule 5 := .or (call s 0 n 0 0) (.and (call s 0 n 0 1) (.lit test))
  .iteLt p 2 (.iteLt s 2 (carryLeaf test a n p) (carryJoin s a n p))
    (if test then feed else .xor (.xor (.out (2*n)) (.out (2*n+1))) feed)

private theorem run_tree (test : Bool) (z cap : Nat) (out X Y : Words.Word)
    (hl : ∀ i, out (2*i) = X i) (hr : ∀ i, out (2*i+1) = Y i)
    (n : Nat) (hn : n ≤ cap) (h a : Nat) (hs : a + 2^h ≤ cap) :
    let go := (carryRule test).run z cap out (h+1)
    let t := CarryMap.tree X (if test then Words.invWord Y else Y) n h a
    go (frame (2^h) a n 0 0) = t.g ∧ go (frame (2^h) a n 0 1) = t.p := by
  induction h generalizing a with
  | zero =>
    cases test
    · change (if a < n then Words.Expr.and (out (2*a)) (out (2*a+1)) else .lit false) = _ ∧
        (if a < n then Words.Expr.xor (out (2*a)) (out (2*a+1)) else .lit true) = _
      rw [hl, hr, CarryMap.tree]
      split <;> exact ⟨rfl, rfl⟩
    · change (if a < n then Words.Expr.and (out (2*a)) (.not (out (2*a+1))) else .lit false) = _ ∧
        (if a < n then Words.Expr.xor (out (2*a)) (.not (out (2*a+1))) else .lit true) = _
      rw [hl, hr, CarryMap.tree]
      split <;> exact ⟨rfl, rfl⟩
  | succ h ih =>
    rw [Nat.pow_succ] at hs
    have pos := Nat.two_pow_pos h
    obtain ⟨gl, pl⟩ := ih a (by omega)
    obtain ⟨gh, ph⟩ := ih (a+2^h) (by omega)
    let go := (carryRule test).run z cap out (h+1)
    let s : Expr 5 := .var 0
    let b : Expr 5 := .var 1
    let m : Expr 5 := .var 2
    let env := fun p => frame (2^(h+1)) a n 0 p
    have half (p) : (s/2).eval z (env p) = 2^h := by
      change 2^(h+1) / 2 = 2^h
      rw [Nat.pow_succ]
      omega
    have lo (p q : Nat) (hq : q ≤ 1) :
        (call (s/2) b m 0 (.lit q)).eval z cap out go (env p) = go (frame (2^h) a n 0 q) := by
      rw [eval_call _ _ _ _ _ _ _ _ _ _ (by rw [half]; omega) (show a ≤ cap by omega)
        hn (Nat.zero_le _) (show q ≤ cap by omega), half]
      rfl
    have hi (p q : Nat) (hq : q ≤ 1) :
        (call (s/2) (b+s/2) m 0 (.lit q)).eval z cap out go (env p) =
          go (frame (2^h) (a+2^h) n 0 q) := by
      have e : (b+s/2).eval z (env p) = a+2^h := congrArg (a + ·) (half p)
      rw [eval_call _ _ _ _ _ _ _ _ _ _ (by rw [half]; omega) (by rw [e]; omega)
        hn (Nat.zero_le _) (show q ≤ cap by omega), half, e]
      rfl
    change (if 2^(h+1) < 2 then _ else (carryJoin s b m (.var 4)).eval z cap out go (env 0)) = _ ∧
      (if 2^(h+1) < 2 then _ else (carryJoin s b m (.var 4)).eval z cap out go (env 1)) = _
    have hbig : ¬ 2^(h+1) < 2 := by rw [Nat.pow_succ]; omega
    erw [ite_eq_right hbig, ite_eq_right hbig, CarryMap.tree]
    change Words.Expr.or ((call (s/2) (b+s/2) m 0 0).eval z cap out go (env 0))
      (.and ((call (s/2) (b+s/2) m 0 1).eval z cap out go (env 0))
        ((call (s/2) b m 0 0).eval z cap out go (env 0))) = _ ∧
      Words.Expr.and ((call (s/2) (b+s/2) m 0 1).eval z cap out go (env 1))
        ((call (s/2) b m 0 1).eval z cap out go (env 1)) = _
    erw [hi 0 0 (by decide), hi 0 1 (by decide), lo 0 0 (by decide), hi 1 1 (by decide),
      lo 1 1 (by decide)]
    unfold go
    rw [gh, ph, gl, pl]
    exact ⟨rfl, rfl⟩

/-- Even addresses supply X, odd addresses Y. Comparison uses the high carry
    of X + (not Y) + 1, so the tested inequality is Y <= X. -/
def carry (test : Bool) (h s n : Expr v) (body : Term (v+1)) : Term v :=
  .iter (h+2) (s+n) (frame s 0 n 0 2) (carryRule test) body

theorem eval_carry (test : Bool) (h s n : Expr v) (body : Term (v+1)) (z : Nat) (x : Bank v)
    (hs : s.eval z x = 2 ^ h.eval z x) (X Y : Words.Word)
    (hl : ∀ i, body.eval z (push (2*i) x) = X i)
    (hr : ∀ i, body.eval z (push (2*i+1) x) = Y i) :
    (carry test h s n body).eval z x =
      if test then Words.ule (h.eval z x) (n.eval z x) Y X
      else Words.add (h.eval z x) X Y (n.eval z x) := by
  let H := h.eval z x
  let N := n.eval z x
  let S := s.eval z x
  let out := fun i => body.eval z (push i x)
  let go := (carryRule test).run z (S+N) out (H+1)
  let env := frame S 0 N 0 2
  have hS : S = 2^H := hs
  have h1 : 1 ≤ S := hS ▸ Nat.two_pow_pos H
  have e (p : Nat) (hp : p ≤ 1) :
      (call (.var 0) 0 (.var 2) 0 (.lit p)).eval z (S+N) out go env =
        go (frame (2^H) 0 N 0 p) := by
    rw [eval_call _ _ _ _ _ _ _ _ _ _ (Nat.le_add_right S N) (Nat.zero_le _)
      (Nat.le_add_left N S) (Nat.zero_le _) (show p ≤ S+N by omega)]
    exact congrArg (fun d => go (frame d 0 N 0 p)) hS
  obtain ⟨eg, ep⟩ := run_tree test z (S+N) out X Y hl hr N (by omega) H 0 (by omega)
  have feed : (Rule.or (call (.var 0) 0 (.var 2) 0 0)
      (.and (call (.var 0) 0 (.var 2) 0 1) (.lit test))).eval z (S+N) out go env =
      Words.carry H N X (if test then Words.invWord Y else Y) (.lit test) := by
    rw [Rule.eval, Rule.eval]
    erw [e 0 (by decide), e 1 (by decide)]
    unfold go
    rw [eg, ep]
    rfl
  rw [carry, Term.eval, eval_frame]
  cases test with
  | true => exact feed
  | false => exact congr (congrArg Words.Expr.xor
      (congr (congrArg Words.Expr.xor (hl N)) (hr N))) feed

#print axioms eval_carry

end CCV.RowCursor.Count
