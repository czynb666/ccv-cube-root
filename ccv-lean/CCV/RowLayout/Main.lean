import CCV.RowLayout.Query
import CCV.RowLayout.Links
import CCV.RowLayout.Examples

namespace CCV.RowLayout
open Model Sharing Lift.Scalar

/-- The family has no description-dependent input pins, constants or sizes. -/
theorem fixed_family (w n m cap : Nat) :
    let L := inputs w n m
    let C := circuit w n m cap
    C.inputs = L ∧ C.size = L + cost w n m ∧ C.size ≤ (64*(L+2))^20 ∧
    (∀ i, i < C.size → C.depth i ≤ 153 * Replay.sizeBits L ^ 2 ∧
      byNumber w n m cap (number w n m i) = C.gate i) ∧
    DivBus C (SeriesDag.layoutBits (11*n)) (latency w n m) (rowBus n (terminal w n m)) ∧
    (∀ p, p < 2*n → DivBus C (1 + Series.rounds (11*n)) (latency w n m)
      (portBus n (terminal w n m) p)) ∧ flag w n m < C.size := by
  obtain ⟨hi, hs⟩ := size_exact w n m cap
  exact ⟨hi, hs, size_le _ _ _ _, fun _ h => ⟨all_depth w n m cap h, byNumber_eq h⟩,
    row_bus _ _ _ _, fun _ h => port_bus w m cap h, flag_lt _ _ _ _⟩

/-- A positive flag supplies its own decoding and legality witnesses. The
    layout statements themselves do not require the comparison cap. -/
theorem accepted_layout {w n : Nat} {desc : List Bool} (hw : desc.length = n * Encoding.stride w)
    (ext : List Bool) (cap : Nat) :
    let C := circuit w n ext.length cap
    let y := C.eval (desc ++ ext)
    let u := terminal w n ext.length
    y (flag w n ext.length) = true ↔
      ∃ gs s, Encoding.decodeBits w n desc = some gs ∧ Encoding.Inputs ext.length gs ∧
        gs.countP BGate.isCmp ≤ cap ∧ bRun (Encoding.codeInput ext) gs = some s ∧
        readRows n u y = IntegerValue.program (net (Encoding.codeInput ext) gs).rows ∧
        readPorts n u y = (net (Encoding.codeInput ext) gs).ports.out ∧
        ∀ p, p < 2*n → y (portBus n u p 0) = (s.out p).isSome := by
  dsimp only
  rw [flag_iff hw ext cap]
  constructor
  · rintro ⟨gs,hd,hx,hc,s,hr⟩
    obtain ⟨rows, ports, _⟩ := layout_correct cap hd hx hr
    exact ⟨gs,s,hd,hx,hc,hr,rows,ports,fun _ hp => presence cap hd hx hr hp⟩
  · rintro ⟨gs,s,hd,hx,hc,hr,_⟩
    exact ⟨gs,hd,hx,hc,s,hr⟩

#print axioms fixed_family
#print axioms accepted_layout
#print axioms layout_correct
#print axioms front_spec
#print axioms byNumber_spec
#print axioms interpret_eq
#print axioms links_match
#print axioms Examples.changing_tapes
#print axioms Examples.empty

end CCV.RowLayout
