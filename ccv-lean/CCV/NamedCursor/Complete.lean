import CCV.NamedCursor.Readout
import CCV.StageCursor.Main

namespace CCV.NamedCursor
open NamedGraph Replay IndexExpr Generator

namespace Plan
variable (P : Plan)

def source := StageCursor.program P.shape
def complete := P.program P.source

theorem source_spec (z i : Nat) (hi : i < (P.middle z).size) :
    P.source.Spec z i ((P.middle z).gate i) :=
  StageCursor.all_gates P.shape z i hi

theorem filled (z : Nat) : P.Gap P.source z := fun i hi _ => P.source_spec z i hi

theorem all_gates (z i : Nat) (hi : i < (P.family z).size) :
    P.complete.Spec z i ((P.family z).gate i) := P.spec _ (P.filled z) i hi

theorem raw_uniform : LogUniform P.complete.gen P.family P.complete.exponent P.complete.budget :=
  P.uniform P.source P.filled

theorem exact_peak (z i : Nat) (hi : i < (P.family z).size) (q : Option Bool) :
    let a := P.complete
    let W := a.width z
    let g := (P.family z).gate i
    let start := a.gen.start (parameter z) q (word W i)
    ∃ t, Run.iter a.gen.step start t = some (a.gen.stop g.tag (g.out W q)) ∧
      Run.peak a.gen.step a.gen.cost start t = a.body.regs * W + 1 :=
  (P.all_gates z i hi).exact_peak q

end Plan

namespace Packet

def gates := plan.complete
def decideTape (m w n s : Nat) (xs : List Bool) := solve (plan.filled (pack m w n s)) xs

theorem gate (m w n s i : Nat) (h : i < (raw m w n s).size) :
    gates.Spec (pack m w n s) i ((raw m w n s).gate i) := spec (plan.filled _) i h

theorem bit (m w n s : Nat) (t : Bool) (xs : List Bool) :
    Observed gates m w n s t xs ((net m w n s).eval xs (if t then result m w n s else flag m w n s)) :=
  evaluate (plan.filled _) t xs

theorem history {m w n s : Nat} {b : Encoding.Extra.Named.Data m w n}
    {d : Encoding.Extra.Named.Task m w n} (h : Encoding.Extra.Named.decode s b = some d) :
    Observed gates m w n s false (List.ofFn b.bits) true ∧
    Observed gates m w n s true (List.ofFn b.bits) (d.state b.input d.time.val d.wire) :=
  historical (plan.filled _) h

theorem decideTape_eq (m w n s : Nat) (xs : List Bool) :
    decideTape m w n s xs = BooleanInput.OrderedPairs.value m w n s xs := solve_eq (plan.filled _) xs

theorem decideTape_iff (m w n s : Nat) (xs : List Bool) (v : Bool) :
    decideTape m w n s xs = some v ↔ ∃ (b : Encoding.Extra.Named.Data m w n) (d : Encoding.Extra.Named.Task m w n),
      xs = List.ofFn b.bits ∧ Encoding.Extra.Named.Reads b d ∧ Model.Named.count d.steps ≤ s ∧
      d.state b.input d.time.val d.wire = v := solve_iff (plan.filled _) xs v

#print axioms Plan.source_spec
#print axioms Plan.all_gates
#print axioms Plan.raw_uniform
#print axioms Plan.exact_peak
#print axioms gate
#print axioms bit
#print axioms history
#print axioms decideTape_iff

end Packet
end CCV.NamedCursor
