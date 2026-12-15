import CCV.MixedDigits.SourceTerms
import CCV.IndexExpr.Generator
import CCV.IndexExpr.Costs

namespace CCV.MixedDigits.Scale
open Sharing IndexExpr Registers Replay

def width (j : Nat) := 4*j+1

def base (b : Nat) (c : Bool) : Bus := treeLow 4 b
  (fun i => if i = 0 then (if c then b+1 else b) else treeUnit b (b+1) 3 i)

def leaf (b j : Nat) (c : Bool) (r : Nat) : Bus :=
  if r < j then base b c else treeUnit b (b+1) 0

def value (j : Nat) (c : Bool) (r : Nat) : Nat := if r < j then 8+c.toNat else 1

variable {j r i : Nat} {c : Bool}

theorem leaf_bit (b j : Nat) (c : Bool) (r i : Nat) :
    leaf b j c r i = b + ((value j c r).testBit i).toNat := by
  by_cases h : i < 4
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> cases c <;> unfold leaf value <;> split <;> rfl
  · have hi : value j c r < 2^i := by
      apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h))
      cases c <;> unfold value <;> split <;> decide
    rw [Nat.testBit_lt_two_pow hi]
    unfold leaf
    split
    · exact ite_eq_right h
    · exact ite_eq_right (show i ≠ 0 by omega)

/-- Filling all leaf slots explicitly preserves the actual pack, not just its value. -/
private theorem fill (join : Bus → Bus → Build Bus) (e a : Bus) (t n : Nat) (f : Nat → Bus)
    (hf : ∀ r, r < 2^t → f r = if r < n then a else e) :
    wordTreeB join e t n (fun _ => a) = wordTreeB join e t (2^t) f := by
  induction t generalizing n f with
  | zero =>
    rw [wordTreeB, wordTreeB, hf 0 (by decide)]
    cases n <;> rfl
  | succ t ih =>
    have h2 : 2^(t+1) = 2^t + 2^t := by rw [Nat.pow_succ, Nat.mul_two]
    have hl := ih (min n (2^t)) f (by
      intro r hr
      rw [hf r (by omega)]
      simp only [Nat.lt_min, hr, and_true])
    have hr := ih (n-min n (2^t)) (fun r => f (2^t+r)) (by
      intro r hr
      rw [hf (2^t+r) (by omega)]
      split <;> split <;> first | rfl | omega)
    rw [wordTreeB, wordTreeB, hl, hr, h2, Nat.min_eq_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel]

def body (j : Nat) (c : Bool) (b : Nat) :=
  let H := Words.scaleHeight j
  wordTreeB (timesB H (width j)) (treeUnit b (b+1) 0) H (2^H) (leaf b j c) (b+2)

private theorem prefaced (p : Nat → Nat → Build Bus) (b : Nat) {a : Pack Bus}
    (he : p b (b+1) (b+2) = a) :
    let u := (seqB (treeLitB false) fun z => seqB (treeLitB true) (p z)) b
    u.size = 1 + (1 + a.size) ∧ u.out = a.out ∧ ∀ i, u.gate (2+i) = a.gate i := by
  subst a
  refine ⟨rfl, rfl, ?_⟩
  intro i
  have h (x : Nat) (c : Bool) : (treeLitB c x).size = 1 := rfl
  simp only [seqB, h, show 2+i = i+1+1 by omega, Nat.add_sub_cancel,
    ite_eq_right (show ¬ i+1+1 < 1 by omega), ite_eq_right (show ¬ i+1 < 1 by omega)]
  rfl

theorem power_body (j : Nat) (c : Bool) (b : Nat) :
    (scalePowerB j c b).size = 1 + (1 + (body j c b).size) ∧
    (scalePowerB j c b).out = (body j c b).out ∧
    ∀ a, (scalePowerB j c b).gate (2+a) = (body j c b).gate a := by
  let H := Words.scaleHeight j
  have hp := fill (timesB H (width j)) (treeUnit b (b+1) 0) (base b c) H j (leaf b j c)
    (fun _ _ => rfl)
  have e : wordTreeB (timesB H (width j)) (treeUnit b (b+1) 0) H j
      (fun _ => base b c) (b+2) = body j c b := congrFun hp _
  exact prefaced (fun z o => wordTreeB (timesB H (width j)) (treeUnit z o 0) H j
    (fun _ => treeLow 4 z (fun i => if i = 0 then (if c then o else z) else treeUnit z o 3 i))) b e

def dag (j : Nat) (c : Bool) := fromInputs 0 (scalePowerB j c)

theorem literal (j : Nat) (c u : Bool) :
    u.toNat < (dag j c).size ∧ (dag j c).gate u.toNat = .lit u := by
  have h := scalePowerB_correct j c
  have hb : u.toNat < (scalePowerB j c 0).size := by
    rw [scalePowerB_size, scalePowerN, prodTreeN]
    cases u <;> exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 2 _)
  have hg := (extend_exact_iff (inputsDag 0) _).mpr h.safe u.toNat hb
  change (dag j c).gate (0 + u.toNat) = _ at hg
  rw [Nat.zero_add] at hg
  refine ⟨Nat.lt_of_lt_of_le hb (Nat.le_add_left _ 0), hg.trans ?_⟩
  cases u <;> rfl

theorem leaf_read (j : Nat) (c : Bool) (r i : Nat) :
    let a := leaf 0 j c r i
    let u := (value j c r).testBit i
    a < (dag j c).size ∧ (dag j c).gate a = .lit u ∧
      (dag j c).eval [] a = u ∧ (dag j c).depth a = 0 := by
  rw [leaf_bit, Nat.zero_add]
  obtain ⟨ha, hg⟩ := literal j c ((value j c r).testBit i)
  exact ⟨ha, hg, (dag j c).eval_lit [] ha hg, (dag j c).depth_lit ha hg⟩

variable {v : Nat}

/-- `c` is the selector between 8 and 9, `r` the position in the padded tree. -/
def pin (j c r i : Expr v) : Expr v :=
  .iteLt r j (.iteLt i 1 c (.iteLt i 3 0 (.iteLt i 4 1 0))) (.iteLt i 1 1 0)

theorem pin_eval (J C R I : Expr v) (z : Nat) (s : Bank v) (hc : C.eval z s = c.toNat) :
    (pin J C R I).eval z s = leaf 0 (J.eval z s) c (R.eval z s) (I.eval z s) := by
  change (if R.eval z s < J.eval z s then (if I.eval z s < 1 then C.eval z s else
    if I.eval z s < 3 then 0 else if I.eval z s < 4 then 1 else 0) else
    if I.eval z s < 1 then 1 else 0) = _
  rw [hc]
  by_cases h : I.eval z s < 4
  · have : I.eval z s = 0 ∨ I.eval z s = 1 ∨ I.eval z s = 2 ∨ I.eval z s = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> unfold leaf <;> split <;> cases c <;> rfl
  · simp only [ite_eq_right h, ite_eq_right (show ¬ I.eval z s < 1 by omega),
      ite_eq_right (show ¬ I.eval z s < 3 by omega), ite_self]
    unfold leaf
    split
    · exact (ite_eq_right h).symm
    · exact (ite_eq_right (show I.eval z s ≠ 0 by omega)).symm

/-- One request space for the base selector, leaf position and bit position. -/
def request (j : Nat) (c : Bool) (r i : Nat) := (r * width j + i)*2 + c.toNat

def limit : Expr 1 :=
  let w := 4 * (Expr.param : Expr 1) + 1
  (2*w).top * 2 * w * 2

def leafCode : Expr 1 :=
  let w := 4 * (Expr.param : Expr 1) + 1
  let q := Expr.idNo
  pin .param (q % 2) (q / 2 / w) (q / 2 % w)

theorem request_lt (c : Bool) (hr : r < 2^Words.scaleHeight j) (hi : i < width j) :
    request j c r i < (j+2)^limit.degree 0 := by
  have e : limit.eval j (arg 0) = 2^Words.scaleHeight j * width j * 2 := by
    rw [Words.scaleHeight, Nat.pow_succ]
    rfl
  have h := (limit.small_of_bound 0 j (arg 0) (fun _ => Nat.zero_lt_one) (Nat.le_refl _)).lt
  rw [e] at h
  exact Nat.lt_trans (lane_bound (lane_bound hr hi) (by cases c <;> decide : c.toNat < 2)) h

theorem leafCode_eval (c : Bool) (r : Nat) (hi : i < width j) :
    leafCode.eval j (arg (request j c r i)) = leaf 0 j c r i := by
  obtain ⟨ha,hb⟩ := lane_unpack (r*width j+i) (by cases c <;> decide : c.toNat < 2)
  obtain ⟨hr,hl⟩ := lane_unpack r hi
  have hc : (Expr.idNo % 2).eval j (arg (request j c r i)) = c.toNat := by
    change (request j c r i) % 2 = c.toNat
    exact hb
  unfold leafCode
  rw [pin_eval (c := c) _ _ _ _ _ _ hc]
  change leaf 0 j c ((((r*width j+i)*2+c.toNat)/2) / width j)
    ((((r*width j+i)*2+c.toNat)/2) % width j) = _
  rw [ha, hr, hl]

theorem leaf_machine (c : Bool) (hr : r < 2^Words.scaleHeight j) (hi : i < width j) :
    let a := leaf 0 j c r i
    let u := (value j c r).testBit i
    leafCode.Returns (limit.degree 0) j (request j c r i) a ∧
    a < (dag j c).size ∧ (dag j c).gate a = .lit u ∧
      (dag j c).eval [] a = u ∧ (dag j c).depth a = 0 := by
  have h := leafCode.returns _ (request_lt c hr hi)
  rw [leafCode_eval c r hi] at h
  exact ⟨h, leaf_read j c r i⟩

end CCV.MixedDigits.Scale
