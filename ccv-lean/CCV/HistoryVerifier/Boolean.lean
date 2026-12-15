import CCV.HistoryVerifier.Device
import CCV.BooleanUniform

namespace CCV.HistoryVerifier.Boolean
open Replay Generator IndexExpr LayerCursor Model
open LayerCursor.Packed (encode shape)

/-- Gate slots are counted, not the binary representation length. Use
    capacity `n`, so no comparison-count advice is supplied. -/
def device (w n m : Nat) : Device :=
  let z := encode w n m n
  ⟨(LayerCursor.Machine.root shape).gen, LayerCursor.Machine.gates shape BooleanUniform.source,
   parameter z, LayerCursor.Machine.width shape BooleanUniform.source z, n, RowLayout.inputs w n m, .binary⟩

def factor := LayerCursor.Machine.peakFactor shape BooleanUniform.source 6

def work (w n m : Nat) := factor * (Capacity.blocks n * sizeBits (RowLayout.inputs w n m)^3)

/-- Independent grammar and consuming execution. External bits follow
    the record region on the same virtual input tape. -/
def legal (w n : Nat) (xs : List Bool) (out : Archive) : Prop :=
  let desc := xs.take (n * Encoding.stride w)
  let ext := xs.drop (n * Encoding.stride w)
  ∃ gs, Encoding.decodeBits w n desc = some gs ∧ Encoding.Inputs ext.length gs ∧
    ∃ s, bRun (Encoding.codeInput ext) gs = some s ∧ s.out = out

private theorem legal_iff (w n : Nat) (xs : List Bool) (out : Archive) :
    legal w n xs out ↔ BooleanUniform.solve w n n (xs.take (n * Encoding.stride w))
      (xs.drop (n * Encoding.stride w)) = some out := by
  rw [BooleanUniform.solve_iff]
  constructor
  · rintro ⟨gs, hd, hi, hr⟩
    have len := (Encoding.decodeBits_eq_some_iff.mp hd).1
    exact ⟨gs, hd, hi, Nat.le_trans List.countP_le_length (Nat.le_of_eq len), hr⟩
  · rintro ⟨gs, hd, hi, _, hr⟩
    exact ⟨gs, hd, hi, hr⟩

theorem implements (w n m : Nat) : (device w n m).Implements (legal w n) (work w n m) := by
  intro xs len
  change xs.length = n * Encoding.stride w + m at len
  refine ⟨Packed.reply BooleanUniform.complete w n m n xs, ?_, ?_⟩
  · intro q hq
    obtain ⟨t, ht, hp, _⟩ := Packed.space BooleanUniform.complete w n m n xs (q := q) hq
    exact ⟨_, Run.of_iter ht hp⟩
  · intro out
    let k := n * Encoding.stride w
    have hd : (xs.take k).length = n * Encoding.stride w := by
      rw [List.length_take, Nat.min_eq_left (by unfold k; omega)]
    have he : (xs.drop k).length = m := by rw [List.length_drop]; unfold k; omega
    rw [legal_iff]
    unfold BooleanUniform.solve Packed.solve Readout.decode
    unfold k at hd he
    rw [hd, he, List.take_append_drop]
    cases Packed.reply BooleanUniform.complete w n m n xs .flag <;> simp [device]

#print axioms implements

end CCV.HistoryVerifier.Boolean
