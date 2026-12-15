import CCV.MixedTail.Tape
import CCV.MixedTail.Cost
import CCV.MixedTail.Envelope
import CCV.BooleanGraph

namespace CCV.MixedTail
open Sharing MixedSeries
open MixedClear (width)

/-- Standalone version: copy all gates through the prescribed output depth. -/
def layered (m L b p w : Nat) := BooleanGraph.bounded (graph m L b p w) (advanceD m L b p w)

def layeredOut (m L b p w : Nat) : MixedDag.Lines := fun i j =>
  BooleanGraph.pin (graph m L b p w) (advanceD m L b p w) (outputs m L b p w i j)

theorem graph_size (m L b p w : Nat) :
    (graph m L b p w).size = inputN m L b w + advanceN m L b p w := by
  simp only [graph, fromInputs, compile, extend_size, program, advanceB_size, inputsDag]

private theorem empty_fits (u : Nat) : Words.FitsSigned u 0 := by
  cases u with
  | zero => unfold Words.FitsSigned; decide
  | succ u => exact SeriesDag.alu_fits (Nat.succ_pos _) (SeriesDag.signed_zero _)

/-- Structural facts do not require a particular input or even a nonempty
    vector. A denominator of one and zero signed words witness them. -/
theorem graph_built (m L b p w : Nat) :
    Mantissa.Built (inputsDag (inputN m L b w)) (program m L b p w) (advanceN m L b p w) ∧
    ∀ i, i < m → DivBus (graph m L b p w) (outWidth m L b p w) (advanceD m L b p w)
      (outputs m L b p w i) := by
  have h1 : 1 < 2^width (L*m) b := Nat.one_lt_two_pow (Nat.ne_of_gt (Nat.succ_pos _))
  obtain ⟨h,hv⟩ := tape_correct (p := p) (w := w) (z := fun _ => 0) (old := fun _ => 0)
    Nat.zero_lt_one h1 (fun _ _ => empty_fits _) (fun _ _ => empty_fits _)
  exact ⟨h,fun i hi => (hv i hi).bus⟩

variable {m L b p w d i : Nat} {z old : Series.IVec}

theorem layered_bus (L b p w : Nat) (hi : i < m) :
    DivBus (layered m L b p w) (outWidth m L b p w) (advanceD m L b p w) (layeredOut m L b p w i) := by
  intro j hj
  have h := (graph_built m L b p w).2 i hi j hj
  have hl := (BooleanGraph.pin_spec _ h.1 h.2).1
  exact ⟨hl,BooleanGraph.bounded_depth _ hl⟩

theorem layered_correct (hd : 0 < d) (hu : d < 2^width (L*m) b)
    (hz : ∀ i, i < L*m → Words.FitsSigned (width (L*m) b) (z i))
    (ho : ∀ i, i < m → Words.FitsSigned w (old i)) :
    MixedDag.VecAt (layered m L b p w) (tape m L b w d z old) (advanceD m L b p w)
      (outWidth m L b p w) m (layeredOut m L b p w) (advance m L d (2^p) z old) := by
  let C := layered m L b p w
  let xs := tape m L b w d z old
  intro i hi
  have hr := (tape_correct (p := p) hd hu hz ho).2 i hi
  have hb := layered_bus L b p w hi
  have he : Rep (dagTrace C xs) ((graph m L b p w).eval xs) C.size (advanceD m L b p w)
      (outWidth m L b p w) (layeredOut m L b p w i) (fun j => .var (outputs m L b p w i j)) := by
    intro j hj
    have h := hr.bus j hj
    exact ⟨(hb j hj).1, (BooleanGraph.pin_spec _ h.1 h.2).2 xs, (hb j hj).2⟩
  exact ⟨hb,he.signedAt_eq.trans hr.value⟩

theorem layered_poly {m L b p w : Nat → Nat}
    (hm : Poly m) (hl : Poly L) (hb : Poly b) (hp : Poly p) (hw : Poly w) :
    Poly (fun i => (layered (m i) (L i) (b i) (p i) (w i)).size) := by
  have hu := MixedClear.width_poly (hl.mul hm) hb
  have hi := (hu.add ((hl.mul hm).mul hu)).add (hm.mul hw)
  have hc : Poly (fun i => (graph (m i) (L i) (b i) (p i) (w i)).size) := by
    simp only [graph_size]
    exact hi.add (advanceN_poly hm hl hb hp hw)
  exact ((hc.of_le fun _ => Nat.min_le_right _ _).add (Poly.const 1)).mul hc

theorem layered_budget : ∃ k, ∀ m L b p w,
    let C := layered m L b p w
    C.inputs = inputN m L b w ∧ C.size ≤ (m+L+b+p+w+2)^k ∧
      ∀ i, i < C.size → C.depth i ≤ depthConst * Series.rounds (m+L+b+p+w+2)^3 := by
  obtain ⟨k,hk⟩ := envelope (fun m L b p w => (layered m L b p w).size) layered_poly
  exact ⟨k,fun m L b p w => ⟨rfl,hk m L b p w,fun _ hi =>
    Nat.le_trans (BooleanGraph.bounded_depth (graph m L b p w) hi) (advanceD_log3 m L b p w)⟩⟩

#print axioms graph_built
#print axioms layered_correct
#print axioms layered_budget

end CCV.MixedTail
