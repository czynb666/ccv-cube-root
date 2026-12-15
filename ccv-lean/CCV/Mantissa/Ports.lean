import CCV.Mantissa.Static

namespace CCV.Mantissa
open Model Lift Lift.Scalar BooleanValue Sharing

/-- The port query and the gate builder do not inspect the data. -/
def readPorts (base cap : Nat) (gs : List BGate) (p : Engine) (xs : List Bool) (a : Nat) :
    Option Bool :=
  let r := scalarB cap gs p
  let C := fromInputs base r
  ((net (fun _ => false) gs).ports.out a).map fun i => C.eval xs ((r base).out i)

variable {xs : List Bool} {gs : List BGate} {base cap cost depth : Nat}
  {s : Store Bool} {p : Engine}

private theorem map_port {a : Option Nat} {m : Nat} {f g : Nat → Bool}
    (hb : ∀ i, a = some i → i < m) (he : ∀ i, i < m → f i = g i) :
    a.map f = a.map g := by
  cases a with
  | none => rfl
  | some i => exact congrArg some (he i (hb i rfl))

private theorem readPorts_eq (hr : bRun (inputEnv xs) gs = some s)
    (he : let a := net (inputEnv xs) gs
          let r := scalarB cap gs p
          ∀ i, i < a.rows.length → (fromInputs base r).eval xs ((r base).out i) =
            decide (1 < Defect.approx (circuit a.rows) a.rows.length (rounds cap) i)) :
    readPorts base cap gs p xs = ports cap (inputEnv xs) gs := by
  obtain ⟨_,cert,_⟩ := history (PosRat.scale (rounds cap)) hr
  have eq := (static_layout (fun _ => false) (inputEnv xs) gs).2.1
  funext a
  dsimp only [readPorts, ports]
  rw [eq]
  exact map_port (cert.compiled.port a).bound he

/-- Conditional only on the independent integer-series implementation, besides
    the input validity and capacity hypotheses of `BooleanValue.ports_correct`. -/
theorem compile_ports (hr : bRun (inputEnv xs) gs = some s) (hc : gs.countP BGate.isCmp ≤ cap)
    (hp : let a := net (inputEnv xs) gs
          SeriesBlock xs base (circuit a.rows) a.rows.length
            (Defect.bits a.rows.length (rounds cap)) p cost depth) :
    let m := (net (fun _ => false) gs).rows.length
    let r := scalarB cap gs p
    Built (inputsDag base) r (circuitN m (rounds cap) cost) ∧
      DivBus (fromInputs base r) m (circuitD m (rounds cap) depth) (r base).out ∧
      readPorts base cap gs p xs = s.out := by
  have h := compile_circuit (ordered (wiring hr).1) (half_circuit _) hp
  dsimp only at h ⊢
  rw [← scalarB_eq] at h
  rw [(static_layout (fun _ => false) (inputEnv xs) gs).1]
  exact ⟨h.1,h.2.1,(readPorts_eq hr h.2.2).trans (ports_correct hr hc)⟩

#print axioms compile_ports

end CCV.Mantissa
