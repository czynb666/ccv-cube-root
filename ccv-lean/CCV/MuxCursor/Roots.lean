import CCV.MuxCursor.Tap
import CCV.MuxCursor.Join

namespace CCV.MuxCursor.Roots
open Registers Replay Sharing IndexExpr
open CCV.IndexExpr.Shape (dim)
open CCV.MuxCursor.Plan (closed eval_closed)

variable (S : Shape)

def pin (z t : Nat) := Lane.data (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z) t
def stride (z : Nat) := Tap.stride (dim S.n z) (dim S.cap z)
def IsTap (z i : Nat) := ∃ t, t < 11*dim S.n z ∧ i = pin S z t

def locate : Expr 1 := Data.pin (closed S.w) (closed S.n) (closed S.m) (closed S.cap) .idNo

def interval : Expr 1 :=
  let n := Form.ofExpr (closed S.n : Expr 1)
  let h := 4096 * Sizes.blocks (n.least (.ofExpr (closed S.cap)))
  let B := 40 * ((8+11*n+h-1).log + 1)
  (Sizes.borrow (.bits (B + 2*h))).term

def test (base step len : Expr 1) : Expr 1 :=
  let i := Expr.idNo
  .iteLt i base 0 <| .iteLt ((i-base)%step) 1 (.iteLt ((i-base)/step) len 1 0) 0

def owns := test ((locate S).subst fun _ => 0) (interval S) (11*closed S.n)

def gate : GateExpr 1 := .bin .nand (.idNo - interval S / 2 - 1) (.idNo - 1)

theorem eval_locate (z t : Nat) : (locate S).eval z (arg t) = pin S z t := by
  rw [locate, Data.eval_pin, eval_closed, eval_closed, eval_closed, eval_closed]; rfl

theorem eval_interval (z : Nat) (x : Bank 1) : (interval S).eval z x = stride S z := by
  let n := Form.ofExpr (closed S.n : Expr 1)
  let h := 4096 * Sizes.blocks (n.least (.ofExpr (closed S.cap)))
  let B := 40 * ((8+11*n+h-1).log + 1)
  have he := (Sizes.borrow (.bits (B + 2*h))).spec z x
  change _ = Tap.stride ((closed S.n).eval z x) ((closed S.cap).eval z x) at he
  rw [eval_closed, eval_closed] at he
  exact he

private theorem test_iff (base step len : Expr 1) (z i : Nat) (hs : 0 < step.eval z (arg i)) :
    let a := base.eval z (arg i)
    let b := step.eval z (arg i)
    let m := len.eval z (arg i)
    0 < (test base step len).eval z (arg i) ↔ ∃ t, t < m ∧ i = a + t*b := by
  intro a b m
  change 0 < (if i < a then 0 else if (i-a)%b < 1 then
    (if (i-a)/b < m then 1 else 0) else 0) ↔ _
  constructor
  · intro h
    split at h
    · omega
    next lo =>
      split at h
      · next rem =>
        split at h
        · next lt =>
          refine ⟨_,lt,?_⟩
          have he := Nat.div_add_mod (i-a) b
          rw [Nat.mul_comm b] at he
          omega
        · omega
      · omega
  · rintro ⟨t, lt, eq⟩
    have e := lane_unpack t (show 0 < b from hs)
    rw [Nat.add_zero] at e
    rw [eq, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right ..)), Nat.add_sub_cancel_left,
      e.2, ite_eq_left Nat.zero_lt_one, e.1, ite_eq_left lt]
    exact Nat.zero_lt_one

theorem owns_iff (z i : Nat) : 0 < (owns S).eval z (arg i) ↔ IsTap S z i := by
  have hs := show 0 < (interval S).eval z (arg i) by
    rw [eval_interval]; exact Tap.positive ..
  have h := test_iff ((locate S).subst fun _ => 0) _ (11*closed S.n) z i hs
  have e : ((locate S).subst fun _ => 0).eval z (arg i) = pin S z 0 := by
    rw [Expr.eval_subst]; exact eval_locate S z 0
  have en : (11*closed S.n : Expr 1).eval z (arg i) = 11*dim S.n z :=
    congrArg (11 * ·) (eval_closed S.n z (arg i))
  refine h.trans ?_
  rw [e, eval_interval, en, IsTap]
  exact exists_congr fun t => and_congr_right fun _ =>
    iff_of_eq (congrArg (i = ·) (Tap.pin_eq _ _ _ _ t).symm)

variable {S} {z i t : Nat}

theorem IsTap.lt (h : IsTap S z i) : i < Graph.first S z := by
  obtain ⟨t, ht, rfl⟩ := h
  exact (Data.data_bounds (dim S.w z) _ (dim S.m z) (dim S.cap z) ht).2

theorem IsTap.valid (h : IsTap S z i) : i < (S.family z).size := by
  rw [Shape.family, Mux.size]
  exact Nat.lt_of_lt_of_le h.lt (Nat.le_add_right ..)

theorem IsTap.eq (h : IsTap S z i) : (S.family z).gate i = Tap.answer (stride S z) i := by
  obtain ⟨t, ht, rfl⟩ := h
  exact Tap.gate (dim S.w z) (dim S.m z) (dim S.cap z) ht

theorem IsTap.eval (h : IsTap S z i) : (gate S).eval z (arg i) = (S.family z).gate i := by
  rw [h.eq]
  change Gate.bin .nand (i - (interval S).eval z (arg i)/2 - 1) (i-1) = _
  rw [eval_interval]; rfl

theorem locate_runs (ht : t < 11*dim S.n z) : (locate S).Returns S.degree z t (pin S z t) := by
  have e := Tap.pin_eq (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z) t
  have le := Nat.le_mul_of_pos_right t (Tap.positive (dim S.n z) (dim S.cap z))
  have lt := (show IsTap S z (pin S z t) from ⟨t, ht, rfl⟩).valid
  have ge : t ≤ pin S z t := Nat.le_trans le (by rw [pin, e]; exact Nat.le_add_left ..)
  rw [← eval_locate]
  exact (locate S).returns S.degree (Nat.lt_of_le_of_lt ge (Nat.lt_of_lt_of_le lt (S.gates z)))

#print axioms owns_iff
#print axioms IsTap.eq
#print axioms IsTap.eval
#print axioms locate_runs

end CCV.MuxCursor.Roots
