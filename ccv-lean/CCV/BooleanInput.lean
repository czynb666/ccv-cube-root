import CCV.BooleanValue
import CCV.Encoding.Accept
import CCV.Encoding.ExtraStrings

namespace CCV.BooleanInput

open Model BooleanValue

/-- Reject the entire description before exposing any numerical port. The data
and the description are finite strings; zero extension does not admit bad loads. -/
def evaluate (w n cap : Nat) (desc ext : List Bool) : Option (Nat → Option Bool) :=
  if (Encoding.acceptBits w n ext.length cap desc.length).eval (Encoding.codeInput desc) then
    (Encoding.decodeBits w n desc).map (ports cap (Encoding.codeInput ext))
  else none

theorem evaluate_iff (w n cap : Nat) (desc ext : List Bool) (out : Nat → Option Bool) :
    evaluate w n cap desc ext = some out ↔
      ∃ gs, Encoding.decodeBits w n desc = some gs ∧ Encoding.Inputs ext.length gs ∧
        gs.countP BGate.isCmp ≤ cap ∧ ∃ s, bRun (Encoding.codeInput ext) gs = some s ∧ s.out = out := by
  rw [evaluate]
  have accept := Encoding.eval_acceptBits w n ext.length cap desc (Encoding.codeInput ext)
  constructor
  · intro e
    split at e
    next ok =>
      obtain ⟨gs,hd,inputs,hc,s,hs⟩ := accept.mp ok
      rw [hd, Option.map_some, ports_correct hs hc] at e
      exact ⟨gs,hd,inputs,hc,s,hs,Option.some.inj e⟩
    next => contradiction
  · rintro ⟨gs,hd,inputs,hc,s,hs,rfl⟩
    rw [ite_eq_left (accept.mpr ⟨gs,hd,inputs,hc,s,hs⟩), hd, Option.map_some, ports_correct hs hc]

theorem reject_iff (w n cap : Nat) (desc ext : List Bool) :
    evaluate w n cap desc ext = none ↔
      (desc.length ≠ n * Encoding.stride w ∨
        ∃ i, i < n ∧ (Encoding.readRow w i (Encoding.codeInput desc)).Malformed) ∨
      ∃ gs, Encoding.decodeBits w n desc = some gs ∧
        (¬ Encoding.Inputs ext.length gs ∨ cap < gs.countP BGate.isCmp ∨
          bRun (Encoding.codeInput ext) gs = none) := by
  rw [← Encoding.eval_rejectBits w n ext.length cap desc (Encoding.codeInput ext),
    Encoding.rejectBits, Words.Expr.eval, Bool.not_eq_true']
  unfold evaluate
  split
  next ok =>
    obtain ⟨_,e,_⟩ := (Encoding.eval_acceptBits w n ext.length cap desc
      (Encoding.codeInput ext)).mp ok
    simp [e, ok]
  next bad => simp [bad]

namespace OrderedPairs

open Encoding.Extra.Named

/-- An ordinary named-wire instance encoded as one finite bit string, with
the assignment, requested time and wire, source labels, and endpoint pairs. -/
def value (m w n cap : Nat) (bs : List Bool) : Option Bool :=
  (Encoding.Extra.Tape.fromList m (size m w n) (2+w+n+n) bs).bind fun b =>
    (decode cap b).bind fun d => ports cap b.input d.gates (d.loc d.time.val d.wire)

theorem value_iff (m w n cap : Nat) (bs : List Bool) (bit : Bool) :
    value m w n cap bs = some bit ↔
      ∃ (b : Data m w n) (d : Task m w n), bs = List.ofFn b.bits ∧ Reads b d ∧
        Model.Named.count d.steps ≤ cap ∧ d.state b.input d.time.val d.wire = bit := by
  have aux (b : Data m w n) (d : Task m w n) (hc : Model.Named.count d.steps ≤ cap) :
      ports cap b.input d.gates (d.loc d.time.val d.wire) = some (d.state b.input d.time.val d.wire) := by
    obtain ⟨s, hs, _⟩ := Model.Named.simulate b.input d.source d.steps
    have count : (Model.Named.compile d.source d.steps).countP BGate.isCmp ≤ cap := by
      rw [Model.Named.compile_count]; exact hc
    rw [Task.gates, ports_correct hs count]
    exact Model.Named.query hs d.time.val d.wire
  unfold value
  constructor
  · intro e
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨d, hd, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨reads,hc⟩ := decode_iff.mp hd
    rw [aux b d hc] at e
    exact ⟨b,d,Encoding.Extra.Tape.fromList_iff.mp hb,reads,hc,Option.some.inj e⟩
  · rintro ⟨b,d,hb,reads,hc,rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨b, Encoding.Extra.Tape.fromList_iff.mpr hb,
      Option.bind_eq_some_iff.mpr ⟨d, decode_iff.mpr ⟨reads,hc⟩, aux b d hc⟩⟩

end OrderedPairs

#print axioms evaluate_iff
#print axioms reject_iff
#print axioms OrderedPairs.value_iff

end CCV.BooleanInput
