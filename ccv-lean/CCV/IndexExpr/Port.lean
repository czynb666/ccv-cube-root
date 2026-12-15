import CCV.IndexExpr.Value
import CCV.IndexExpr.Generator
import CCV.Sharing.Address

namespace CCV.IndexExpr
open Registers Replay SeriesDag RowLayout

inductive Port where
  | flag
  | present (p : Nat)
  | value (p : Nat)

namespace Port
variable {v w n m cap : Nat} {q : Port}

def tag : Port → Nat
  | .flag => 0
  | .present _ => 1
  | .value _ => 2

def number : Port → Nat
  | .flag => 0
  | .present p | .value p => p

def Valid (n : Nat) : Port → Prop
  | .flag => True
  | .present p | .value p => p < 2*n

def address (w n m cap : Nat) : Port → Nat
  | .flag => RowLayout.flag w n m
  | .present p => Encoded.present w n m p
  | .value p => Encoded.valuePin w n m cap p

theorem visible (w m cap : Nat) (h : q.Valid n) :
    let C := Encoded.graph w n m cap
    let u := q.address w n m cap
    u < C.size ∧ C.depth u ≤
      4097 * Capacity.blocks cap * (Encoded.depthFactor * sizeBits (inputs w n m)^3) := by
  obtain ⟨hf, hp, hv⟩ := Encoded.graph_depth_polylog w n m cap
  cases q with
  | flag => exact hf
  | present p => exact hp p h
  | value p => rw [address, ← Encoded.values_eq]; exact hv p h

/-- Only the dimensions used by the physical address are encoded. In
    particular the cap can be larger than the entire input tape. -/
def request (w n m cap : Nat) (q : Port) : Nat :=
  let b := inputs w n m + 2
  ((((field w n * b + n) * b + m) * b + min n cap) * b + q.number) * 3 + q.tag

private theorem append_lt {x b y k : Nat} (hx : x < b^k) (hy : y < b) :
    x*b+y < b^(k+1) := by
  rw [Nat.pow_succ]
  have h := Nat.mul_le_mul_right b hx
  rw [Nat.succ_mul] at h
  omega

theorem tag_lt (q : Port) : q.tag < 3 := by cases q <;> simp [tag]

theorem digits (w m : Nat) (h : q.Valid n) :
    let b := inputs w n m + 2
    field w n < b ∧ n < b ∧ m < b ∧ min n cap < b ∧ q.number < b := by
  have hs := real_scale w n m
  unfold Encoding.scale at hs
  intro b
  have hp : q.number ≤ 2*n := by
    cases q with
    | flag => exact Nat.zero_le _
    | present p | value p => exact Nat.le_of_lt h
  unfold b
  omega

theorem request_lt (w m cap : Nat) (h : q.Valid n) :
    q.request w n m cap < (inputs w n m + 2)^7 := by
  obtain ⟨hw, hn, hm, hc, hp⟩ := digits (cap := cap) w m h
  let b := inputs w n m + 2
  have h1 : field w n < b^1 := by rw [Nat.pow_one]; exact hw
  have h5 := append_lt (append_lt (append_lt (append_lt h1 hn) hm) hc) hp
  change _ < b^5 at h5
  have h3 : 3 ≤ b^2 := Nat.le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_left (by unfold b; omega) 2)
  have ht := q.tag_lt
  change _ * 3 + q.tag < b^(5+2)
  rw [Nat.pow_add]
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left _ h3)
  change ((((field w n * b + n) * b + m) * b + min n cap) * b + q.number) * 3 + q.tag < b^5 * 3
  omega

def select (w n m c p t : Expr v) : Expr v :=
  .iteLt t 1 (Rows.flag w n m) (.iteLt t 2 (Rows.present w n m p) (valuePin w n m c p))

private def pick (w n m c p t : Nat) : Nat :=
  if t < 1 then RowLayout.flag w n m else
  if t < 2 then Encoded.present w n m p else Encoded.valuePin w n m c p

private theorem eval_select (w n m c p t : Expr v) (z : Nat) (s : Bank v) :
    (select w n m c p t).eval z s = pick (w.eval z s) (n.eval z s) (m.eval z s)
      (c.eval z s) (p.eval z s) (t.eval z s) := by
  change (if t.eval z s < 1 then (Rows.flag w n m).eval z s else
    if t.eval z s < 2 then (Rows.present w n m p).eval z s else (valuePin w n m c p).eval z s) = _
  rw [Rows.eval_flag, Rows.eval_present, eval_valuePin]
  rfl

private theorem pick_eq (q : Port) (w n m c : Nat) :
    pick (field w n) n m (min n c) q.number q.tag = q.address w n m c := by
  have hw : field (field w n) n = field w n := by cases n <;> simp [field]
  cases q with
  | flag => exact congrArg (fun a => acceptPin a n m) hw
  | present p => exact congrArg (fun a => portBus n (RowLayout.address a n m) p 0) hw
  | value p =>
    change Encoded.valuePin (field w n) n m (min n c) p = Encoded.valuePin w n m c p
    rw [Encoded.valuePin, Encoded.valuePin, field_inputs, RowLayout.cost, hw,
      Nat.min_eq_right (Nat.min_le_left n c)]
    rfl

def decode (b i : Expr v) : Expr v :=
  let a := i / 3
  let d := a / b
  let e := d / b
  let f := e / b
  select (f / b) (f % b) (e % b) (d % b) (a % b) (i % 3)

def selector : Expr 1 := decode (.param + 2) .idNo

private theorem decode_ok (b i : Expr v) (z : Nat) (s : Bank v) :
    (decode b i).eval z s =
    let B := b.eval z s
    let I := i.eval z s
    let a := I/3
    let d := a/B
    let e := d/B
    let f := e/B
    pick (f/B) (f%B) (e%B) (d%B) (a%B) (I%3) := by
  rw [decode, eval_select]
  rfl

theorem eval_selector (w m cap : Nat) (h : q.Valid n) :
    selector.eval (inputs w n m) (arg (q.request w n m cap)) = q.address w n m cap := by
  obtain ⟨_, hn, hm, hc, hp⟩ := digits (cap := cap) w m h
  rw [selector, decode_ok]
  let b := inputs w n m + 2
  let x := field w n * b + n
  let y := x * b + m
  let u := y * b + min n cap
  let a := u * b + q.number
  let i := a * 3 + q.tag
  change pick (i/3/b/b/b/b) (i/3/b/b/b%b) (i/3/b/b%b) (i/3/b%b) (i/3%b) (i%3) = _
  obtain ⟨e₁, t⟩ := Sharing.lane_unpack a q.tag_lt
  obtain ⟨e₂, p⟩ := Sharing.lane_unpack u hp
  obtain ⟨e₃, c⟩ := Sharing.lane_unpack y hc
  obtain ⟨e₄, l⟩ := Sharing.lane_unpack x hm
  obtain ⟨e₅, k⟩ := Sharing.lane_unpack (field w n) hn
  rw [e₁, t, e₂, p, e₃, c, e₄, l, e₅, k]
  exact pick_eq q w n m cap

#print axioms visible
#print axioms request_lt
#print axioms eval_selector

end Port
end CCV.IndexExpr
