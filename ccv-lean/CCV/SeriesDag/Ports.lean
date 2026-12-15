import CCV.SeriesDag.Eval
import CCV.SeriesDag.Source
import CCV.Mantissa.Ports

namespace CCV.SeriesDag
open Sharing Model Lift.Scalar BooleanValue

def sourceEngine (base : Nat) (gs : List BGate) (m B : Nat) : Mantissa.Engine := fun q =>
  seqB (sourceB base gs) (fun p => evalB B m p q)

def sourceCost (base m B : Nat) := base + 2 + evalN B m
def sourceDepth (m B : Nat) := 1 + evalD B m

def rowsOf (gs : List BGate) := (net (fun _ => false) gs).rows.length

def portEngine (base cap : Nat) (gs : List BGate) :=
  let m := rowsOf gs
  sourceEngine base gs m (Defect.bits m (rounds cap))

def portsB (base cap : Nat) (gs : List BGate) := Mantissa.scalarB cap gs (portEngine base cap gs)

def readPorts (base cap : Nat) (gs : List BGate) :=
  Mantissa.readPorts base cap gs (portEngine base cap gs)

variable {base cap : Nat} {gs : List BGate} {xs : List Bool} {s : Store Bool}

theorem source_block (hlen : xs.length ≤ base ∨ Encoding.Inputs base gs)
    (hr : bRun (inputEnv xs) gs = some s) (h : Nat) :
    let rs := (net (inputEnv xs) gs).rows
    let m := rs.length
    let B := Defect.bits m h
    Mantissa.SeriesBlock xs base (circuit rs) m B (sourceEngine base gs m B)
      (sourceCost base m B) (sourceDepth m B) := by
  intro rs m B v hx
  refine withLayout_computes (prep := sourceB base gs) (N := base+2) (D := 1)
    (ordered (wiring hr).1) (Defect.tau_bits_le m h) ?_
  intro b hb
  rcases hlen with hlen | he
  · exact source_spec_bits hx hb hlen gs
  · exact source_spec hx hb he

/-- Fixed syntax, varying external input. No assumption about an arithmetic
    engine, intermediate weights, stage correctness or source polarity. -/
theorem compile_ports (hlen : xs.length ≤ base ∨ Encoding.Inputs base gs)
    (hr : bRun (inputEnv xs) gs = some s) (hc : gs.countP BGate.isCmp ≤ cap) :
    let m := rowsOf gs
    let h := rounds cap
    let B := Defect.bits m h
    let a := portsB base cap gs
    Mantissa.Built (inputsDag base) a (Mantissa.circuitN m h (sourceCost base m B)) ∧
      DivBus (fromInputs base a) m (Mantissa.circuitD m h (sourceDepth m B)) (a base).out ∧
      readPorts base cap gs xs = s.out := by
  intro m h B a
  have hp := source_block hlen hr h
  have eq : (net (inputEnv xs) gs).rows.length = m :=
    (Mantissa.static_layout (inputEnv xs) (fun _ => false) gs).1
  dsimp only at hp
  rw [eq] at hp
  refine Mantissa.compile_ports (base := base) (p := portEngine base cap gs)
    (cost := sourceCost base m B) (depth := sourceDepth m B) hr hc ?_
  dsimp only
  rw [eq]
  exact hp

#print axioms source_block
#print axioms compile_ports

end CCV.SeriesDag
