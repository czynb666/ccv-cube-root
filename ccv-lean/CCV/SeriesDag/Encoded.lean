import CCV.SeriesDag.Finish
import CCV.RowLayout.Readout

namespace CCV.SeriesDag.Encoded
open Sharing RowLayout Model

/-- No decoded syntax is passed to either phase. The cap can be clipped for
    continuation, since each record contains at most one comparison. -/
def suffixB (w n m cap : Nat) := finishB n (min n cap) (terminal w n m)
def graph (w n m cap : Nat) := compile (circuit w n m cap) (suffixB w n m cap)
def values (w n m cap : Nat) := (suffixB w n m cap (circuit w n m cap).size).out
def present (w n m p : Nat) := portBus n (terminal w n m) p 0
def depthBound (w n m cap : Nat) := latency w n m + finishD n (min n cap)

def ports (w n m cap : Nat) (xs : List Bool) (p : Nat) : Option Bool :=
  let C := graph w n m cap
  if p < 2*n ∧ C.eval xs (present w n m p) = true then some (C.eval xs (values w n m cap p)) else none

/-- A single gate is queried for each of acceptance, presence and value.
    The outer length check just selects the declared input shape. -/
def read (w n cap : Nat) (desc ext : List Bool) : Option (Nat → Option Bool) :=
  let m := ext.length
  let xs := desc ++ ext
  if desc.length = n * Encoding.stride w ∧ (graph w n m cap).eval xs (flag w n m) = true then
    some (ports w n m cap xs)
  else none

variable {w n m cap p : Nat} {desc ext : List Bool} {gs : List BGate} {s : Store Bool}

theorem compiled (hd : Encoding.decodeBits w n desc = some gs)
    (hx : Encoding.Inputs ext.length gs) (hr : bRun (Encoding.codeInput ext) gs = some s)
    (hc : gs.countP BGate.isCmp ≤ cap) :
    let m := ext.length
    Mantissa.Built (circuit w n m cap) (suffixB w n m cap) (finishN n (min n cap)) ∧
      DivBus (graph w n m cap) (2*n) (depthBound w n m cap) (values w n m cap) ∧
      ∀ i, i < 2*n → (graph w n m cap).eval (desc ++ ext) (values w n m cap i) = (s.out i).getD false := by
  have hn := Nat.le_of_eq (Encoding.decodeBits_eq_some_iff.mp hd).1
  have hcmp : gs.countP BGate.isCmp ≤ n := Nat.le_trans List.countP_le_length hn
  exact compile_finish (RowLayout.compiled cap hd hx hr) hr hn (Nat.le_min.mpr ⟨hcmp,hc⟩)

theorem flag_eval (w n m cap : Nat) (xs : List Bool) :
    (graph w n m cap).eval xs (flag w n m) = (circuit w n m cap).eval xs (flag w n m) :=
  extend_eval_old _ _ _ (flag_lt w n m cap)

theorem present_eval (cap : Nat) (hd : Encoding.decodeBits w n desc = some gs)
    (hx : Encoding.Inputs ext.length gs) (hr : bRun (Encoding.codeInput ext) gs = some s)
    (hp : p < 2*n) :
    (graph w n ext.length cap).eval (desc ++ ext) (present w n ext.length p) = (s.out p).isSome := by
  have h := (port_bus w ext.length cap hp 0 (by omega)).1
  exact (extend_eval_old _ _ _ h).trans (presence cap hd hx hr hp)

theorem ports_eq (hd : Encoding.decodeBits w n desc = some gs)
    (hx : Encoding.Inputs ext.length gs) (hr : bRun (Encoding.codeInput ext) gs = some s)
    (hc : gs.countP BGate.isCmp ≤ cap) : ports w n ext.length cap (desc ++ ext) = s.out := by
  funext p
  dsimp only [ports]
  by_cases hp : p < 2*n
  · rw [present_eval cap hd hx hr hp, (compiled hd hx hr hc).2.2 p hp]
    cases s.out p <;> simp [hp]
  · rw [ite_eq_right (fun h => hp h.1)]
    cases h : s.out p with
    | none => rfl
    | some b =>
      have t := ((Encoding.bRun_shape hr).2.2.2 p).mp ⟨b,h⟩
      exact False.elim (hp (by simpa only [(Encoding.decodeBits_eq_some_iff.mp hd).1] using t.lt))

theorem accepted (w n cap : Nat) (desc ext : List Bool) :
    (desc.length = n * Encoding.stride w ∧
      (graph w n ext.length cap).eval (desc ++ ext) (flag w n ext.length) = true) ↔
      (Encoding.acceptBits w n ext.length cap desc.length).eval (Encoding.codeInput desc) = true := by
  rw [flag_eval]
  by_cases hw : desc.length = n * Encoding.stride w
  · rw [and_iff_right hw, flag_iff hw, Encoding.eval_acceptBits _ _ _ _ _ (Encoding.codeInput ext)]
  · simp only [hw, false_and, Encoding.acceptBits, ite_false, Words.Expr.eval, Bool.false_eq_true]

theorem read_eq (w n cap : Nat) (desc ext : List Bool) :
    read w n cap desc ext = IntegerValue.evaluate w n cap desc ext := by
  simp only [read, IntegerValue.evaluate, accepted]
  split
  next h =>
    obtain ⟨gs,hd,hx,hc,s,hr⟩ := (Encoding.eval_acceptBits _ _ _ _ desc (Encoding.codeInput ext)).mp h
    rw [hd, Option.map_some, ports_eq hd hx hr hc,
      IntegerValue.ports_correct hr (Nat.le_of_eq (Encoding.decodeBits_eq_some_iff.mp hd).1) hc]
  · rfl

theorem read_iff (w n cap : Nat) (desc ext : List Bool) (out : Nat → Option Bool) :
    read w n cap desc ext = some out ↔
      ∃ gs, Encoding.decodeBits w n desc = some gs ∧ Encoding.Inputs ext.length gs ∧
        gs.countP BGate.isCmp ≤ cap ∧ ∃ s, bRun (Encoding.codeInput ext) gs = some s ∧ s.out = out := by
  rw [read_eq, IntegerValue.evaluate_iff]

#print axioms compiled
#print axioms ports_eq
#print axioms accepted
#print axioms read_eq
#print axioms read_iff

end CCV.SeriesDag.Encoded
