import CCV.LayerCursor.Address
import CCV.LayerCursor.Header
import CCV.LayerCursor.Readout

namespace CCV.LayerCursor.Machine
open IndexExpr MuxCursor Replay SeriesDag
open IndexExpr.Shape (dim)

variable (S : Shape) (a : Code)

def root := (Address.selector S (depthExpr S)).pin
def gates := (Lift.program S a).gen

/-- Use one word format for the source, copies, header and output lookup. -/
def exponent := max (max a.exponent (Lift.program S a).exponent)
  (max (Header.exponent S) (Address.exponent S (depthExpr S)))

def width (z : Nat) := exponent S a * sizeBits z
def gateCost := Lift.space S a (exponent S a)
def rootCost := (root S).regs * exponent S a + 1
def shortCost := max (rootCost S a) (exponent S a + gateCost S a)

theorem source_le : a.exponent ≤ exponent S a := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
theorem gate_le : (Lift.program S a).exponent ≤ exponent S a :=
  Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
theorem header_le : Header.exponent S ≤ exponent S a := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
theorem root_le : Address.exponent S (depthExpr S) ≤ exponent S a :=
  Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)

variable {S a} {z w n m cap : Nat} {q : Port}

theorem original (h : Represents S z w n m cap) (hs : Source S a z) :
    Implements a.gen (parameter z) (Encoded.graph w n m cap) (width S a z)
      ((a.body.regs * exponent S a + 1) * sizeBits z) := by
  rw [← h.graph]
  have fit := Expr.fit_degree z (Nat.le_trans (Lift.base_le S a) (gate_le S a))
  exact ⟨Nat.le_trans (S.gates z) fit, Nat.le_trans (S.inputs_le z) fit,
    fun i hi => (hs i hi).runs_of_le (source_le S a)⟩

theorem layered (h : Represents S z w n m cap) (hs : Source S a z) :
    Implements (gates S a) (parameter z) (BooleanGraph.net w n m cap) (width S a z)
      (gateCost S a * sizeBits z) := by
  rw [BooleanGraph.net, ← h.graph]
  exact Lift.implements hs (gate_le S a) _

theorem uniform (hs : ∀ z, Source S a z) :
    LogUniform (gates S a) (fun z => BooleanGraph.net (dim S.w z) (dim S.n z)
      (dim S.m z) (dim S.cap z)) (exponent S a) (gateCost S a) :=
  Lift.uniform hs (gate_le S a) (fun z => Encoded.depthBound (dim S.w z) (dim S.n z)
    (dim S.m z) (dim S.cap z))

theorem layout (a : Code) (h : Represents S z w n m cap) (j : Header.Field) :
    let g := (Header.code S).gen
    let W := width S a z
    let v := Header.answer (Encoded.graph w n m cap) (Encoded.depthBound w n m cap) j
    Run g.step g.cost (((Header.code S).regs * exponent S a + 1) * sizeBits z)
      (g.start (parameter z) none (word W (Header.key j))) (g.stop .inp (word W v)) ∧
      num (word W v) = v := Header.run h (header_le S a) j

theorem fits (a : Code) (h : Represents S z w n m cap) (hq : q.Valid n) :
    let W := width S a z
    num (word W (Address.request q)) = Address.request q ∧
    num (word W (Readout.pin w n m cap q)) = Readout.pin w n m cap q := by
  have hv : q.Valid (dim S.n z) := by rwa [h.records]
  have fit := Address.fits S (depthExpr S) hv (root_le S a)
  dsimp only at fit
  rw [h.graph, h.depth_eq, h.address] at fit
  exact ⟨num_word fit.1, num_word fit.2⟩

/-- The root machine consumes a port request, never a physical gate ID. -/
theorem address (a : Code) (h : Represents S z w n m cap) (hq : q.Valid n) :
    let f := (root S).gen
    let W := width S a z
    Run f.step f.cost (rootCost S a * sizeBits z)
      (f.start (parameter z) none (word W (Address.request q)))
      (f.stop .inp (word W (Readout.pin w n m cap q))) := by
  have hv : q.Valid (dim S.n z) := by rwa [h.records]
  have run := Address.run S (depthExpr S) hv (root_le S a)
  dsimp only at run
  rw [h.graph, h.depth_eq, h.address] at run
  exact run

#print axioms original
#print axioms layered
#print axioms uniform
#print axioms layout
#print axioms fits
#print axioms address

end CCV.LayerCursor.Machine
