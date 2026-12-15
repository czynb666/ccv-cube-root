import CCV.BooleanGraph
import CCV.IndexExpr.Port

namespace CCV.LayerCursor.Readout
open IndexExpr Model SeriesDag

/-- The last-layer copy of the gate named by a port request. -/
def pin (w n m cap : Nat) (q : Port) : Nat :=
  BooleanGraph.out w n m cap (q.address w n m cap)

/-- Each valid request names a physical gate and preserves the original
    gate's value on every tape, including tapes that will be rejected. -/
theorem visible (w m cap : Nat) {n : Nat} {q : Port} (h : q.Valid n) :
    pin w n m cap q < (BooleanGraph.net w n m cap).size ∧
    ∀ xs, (BooleanGraph.net w n m cap).eval xs (pin w n m cap q) =
      (Encoded.graph w n m cap).eval xs (q.address w n m cap) := by
  obtain ⟨hf, hp, hv⟩ := Encoded.graph_outputs w n m cap
  have hu : q.address w n m cap < (Encoded.graph w n m cap).size ∧
      (Encoded.graph w n m cap).depth (q.address w n m cap) ≤ Encoded.depthBound w n m cap := by
    cases q with
    | flag => exact hf
    | present p => exact hp p h
    | value p => rw [Port.address, ← Encoded.values_eq]; exact hv p h
  exact BooleanGraph.pin_spec _ hu.1 hu.2

/-- Only the responses to valid requests are constrained. -/
def Reads (w n m cap : Nat) (xs : List Bool) (b : Port → Bool) : Prop :=
  ∀ q : Port, q.Valid n → b q = (BooleanGraph.net w n m cap).eval xs (pin w n m cap q)

/-- A missing slot is distinct from a present port carrying `false`. -/
def ports (n : Nat) (b : Port → Bool) (p : Nat) : Option Bool :=
  if p < 2*n ∧ b (.present p) = true then some (b (.value p)) else none

/-- Check the declared description length separately from the flag. The
    outer `none` rejects the whole input; an inner `none` omits one slot. -/
def decode (w n len : Nat) (b : Port → Bool) : Option (Nat → Option Bool) :=
  if len = n * Encoding.stride w ∧ b .flag = true then some (ports n b) else none

variable {w n m cap : Nat} {xs desc ext : List Bool} {b : Port → Bool}

/-- Reassemble the entire output function, independently of acceptance. -/
theorem ports_eq (hb : Reads w n m cap xs b) :
    ports n b = BooleanGraph.outputs w n m cap xs := by
  funext p
  by_cases hp : p < 2*n
  · simp only [ports, BooleanGraph.outputs, hb (.present p) hp, hb (.value p) hp,
      pin, Port.address, Encoded.values_eq]
  · simp [ports, BooleanGraph.outputs, hp]

/-- The decoder uses only response bits and shape information. -/
theorem decode_eq (hb : Reads w n ext.length cap (desc ++ ext) b) :
    decode w n desc.length b = BooleanGraph.solve w n cap desc ext := by
  simp only [decode, BooleanGraph.solve, ports_eq hb, hb .flag trivial, pin, Port.address]

/-- The flag alone suffices for the acceptance test once the description
    length has been checked. No presence or value query is needed here. -/
theorem flag_iff {bit : Bool}
    (hf : bit = (BooleanGraph.net w n ext.length cap).eval (desc ++ ext)
      (pin w n ext.length cap .flag)) :
    (desc.length = n * Encoding.stride w ∧ bit = true) ↔
      ∃ gs, Encoding.decodeBits w n desc = some gs ∧ Encoding.Inputs ext.length gs ∧
        gs.countP BGate.isCmp ≤ cap ∧ ∃ s, bRun (Encoding.codeInput ext) gs = some s := by
  rw [hf, (visible w ext.length cap (n := n) (q := .flag) trivial).2, Port.address,
    Encoded.accepted, Encoding.eval_acceptBits w n ext.length cap desc (Encoding.codeInput ext)]

/-- Acceptance with a specified archive is equivalent to a successful
    execution of the decoded records under the input and capacity checks. -/
theorem accept_iff (hb : Reads w n ext.length cap (desc ++ ext) b) (result : Nat → Option Bool) :
    decode w n desc.length b = some result ↔
      ∃ gs, Encoding.decodeBits w n desc = some gs ∧ Encoding.Inputs ext.length gs ∧
        gs.countP BGate.isCmp ≤ cap ∧ ∃ s, bRun (Encoding.codeInput ext) gs = some s ∧
          s.out = result := by
  rw [decode_eq hb, BooleanGraph.solve_iff]

/-- Rejection covers wrong length, malformed records, missing external
    inputs, excess comparisons and a failed consuming run. -/
theorem reject_iff (hb : Reads w n ext.length cap (desc ++ ext) b) :
    decode w n desc.length b = none ↔
      (desc.length ≠ n * Encoding.stride w ∨
        ∃ i, i < n ∧ (Encoding.readRow w i (Encoding.codeInput desc)).Malformed) ∨
      ∃ gs, Encoding.decodeBits w n desc = some gs ∧
        (¬ Encoding.Inputs ext.length gs ∨ cap < gs.countP BGate.isCmp ∨
          bRun (Encoding.codeInput ext) gs = none) := by
  rw [decode_eq hb, BooleanGraph.reject_iff]

variable {gs : List BGate} {s : Store Bool}

/-- A successful run identifies the flag and all slots, including absent
    slots and indices outside the reserved range. -/
theorem of_bRun (hb : Reads w n ext.length cap (desc ++ ext) b)
    (hd : Encoding.decodeBits w n desc = some gs) (hx : Encoding.Inputs ext.length gs)
    (hc : gs.countP BGate.isCmp ≤ cap) (hr : bRun (Encoding.codeInput ext) gs = some s) :
    b .flag = true ∧ ports n b = s.out := by
  have he := (accept_iff hb s.out).mpr ⟨gs, hd, hx, hc, s, hr, rfl⟩
  unfold decode at he
  split at he
  next h => exact ⟨h.2, Option.some.inj he⟩
  next => contradiction

/-- The two individual bits at every valid index recover presence and the
    value with the circuit's `false` default, even for an empty slot. -/
theorem bits_of_bRun (hb : Reads w n ext.length cap (desc ++ ext) b)
    (hd : Encoding.decodeBits w n desc = some gs) (hx : Encoding.Inputs ext.length gs)
    (hc : gs.countP BGate.isCmp ≤ cap) (hr : bRun (Encoding.codeInput ext) gs = some s)
    {p : Nat} (hp : p < 2*n) :
    b (.present p) = (s.out p).isSome ∧ b (.value p) = (s.out p).getD false := by
  have bit (q : Port) (h : q.Valid n) :=
    (hb q h).trans ((visible w ext.length cap h).2 (desc ++ ext))
  rw [bit (.present p) hp, bit (.value p) hp, Port.address, Port.address, ← Encoded.values_eq]
  exact ⟨Encoded.present_eval cap hd hx hr hp, (Encoded.compiled hd hx hr hc).2.2 p hp⟩

#print axioms visible
#print axioms ports_eq
#print axioms decode_eq
#print axioms flag_iff
#print axioms accept_iff
#print axioms reject_iff
#print axioms of_bRun
#print axioms bits_of_bRun

end CCV.LayerCursor.Readout
