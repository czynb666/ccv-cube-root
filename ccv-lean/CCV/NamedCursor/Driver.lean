import CCV.NamedCursor.Bus
import CCV.NamedCursor.Pointer

namespace CCV.NamedCursor
open Replay NamedGraph IndexExpr Generator
open CCV.MuxCursor (Code)

namespace Plan

variable (P : Plan) (f c : Code)

def Encodes (z : Nat) : Prop := ∀ i, i < (P.first z).size → f.Spec z i ((P.first z).gate i)

theorem linked_uniform (hf : ∀ z, P.Encodes f z) (hc : ∀ z, P.Gap c z) :
    let a := P.linked f c
    LogUniform a.gen P.family a.exponent a.budget :=
  (P.linked f c).uniform P.degree (P.stitch_radius ..) P.size P.inputs
    (fun z => P.linked_spec f c (hf z) (hc z))

/-- The original unmodified Roots.selector and size tape, when `z` is the
    named length. A single instance need not encode every other shape. -/
theorem evaluate_tape {z : Nat} (hz : z = tape (P.M z) (P.W z) (P.N z))
    (hf : P.Encodes f z) (hc : P.Gap c z) (t : Bool) (xs : List Bool) :
    let m := P.M z
    let w := P.W z
    let n := P.N z
    let s := P.S z
    let a := P.linked f c
    let W := Bootstrap.width a Roots.selector P.degree z
    let init := Boot.start Roots.selector.pin.gen a.gen (parameter z) (word W (Roots.request m w n s t))
    let v := (net m w n s).eval xs (if t then result m w n s else flag m w n s)
    ∃ u, Run.iter (Boot.next (parameter z) xs) init u =
        some (.eval (final a.gen (word W (Roots.address m w n s t)) v)) ∧
      Run.peak (Boot.next (parameter z) xs) Boot.live init u ≤
        Bootstrap.work a Roots.selector P.degree z (limit m w n s) ∧
      Boot.workspace (parameter z) xs init u ≤
        Bootstrap.coefficient a Roots.selector P.degree 1 1 * Capacity.blocks s * sizeBits z^3 := by
  intro m w n s a W init v
  change z = tape m w n at hz
  have hi : Roots.request m w n s t < (z+2)^P.degree := by
    rw [hz]
    exact Nat.lt_of_lt_of_le (Roots.request_lt ..) (Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..))
  have he : Roots.selector.eval z (arg (Roots.request m w n s t)) = Roots.address m w n s t := by
    rw [hz]; exact Roots.selector_eq ..
  obtain ⟨u,hu,hb,hw⟩ := Bootstrap.evaluate a Roots.selector P.degree t xs (P.size z)
    (P.inputs z) (P.linked_spec f c hf hc) hi he
  refine ⟨u,hu,hb,Nat.le_trans hw ?_⟩
  change 9 * Bootstrap.work a Roots.selector P.degree z (limit m w n s) + 16 ≤ _
  rw [hz]
  exact Bootstrap.work_le_tape a Roots.selector P.degree m w n s

end Plan

namespace Packet

variable {m w n s : Nat} {f c : Code}
  (hf : plan.Encodes f (pack m w n s)) (hc : plan.Gap c (pack m w n s))

include hf hc in
theorem run (t : Bool) (xs : List Bool) :
    let z := pack m w n s
    let a := plan.linked f c
    let W := width a z
    let init := Boot.start plan.pointer.pin.gen a.gen (parameter z) (word W (Roots.request m w n s t))
    let v := (net m w n s).eval xs (if t then result m w n s else flag m w n s)
    Run (Boot.next (parameter z) xs) Boot.live (Bootstrap.work a plan.pointer plan.degree z (limit m w n s))
      init (.eval (final a.gen (word W (Roots.address m w n s t)) v)) := by
  have hg := plan.size (pack m w n s)
  have hx := plan.inputs (pack m w n s)
  have ha := plan.linked_spec f c hf hc
  rw [raw_eq] at hg hx ha
  exact Bootstrap.run _ _ _ t xs hg hx ha (request_lt ..) (select ..)

include hf hc in
theorem observe (t : Bool) (xs : List Bool) :
    Observed (plan.linked f c) m w n s t xs
      ((net m w n s).eval xs (if t then result m w n s else flag m w n s)) := by
  obtain ⟨u,hu,hb,hw⟩ := Registers.workspace (run hf hc t xs)
  exact ⟨u,hu,hb,Nat.le_trans hw (budget ..)⟩

def readBit (t : Bool) (xs : List Bool) (hf : plan.Encodes f (pack m w n s))
    (hc : plan.Gap c (pack m w n s)) :=
  let a := plan.linked f c
  let z := pack m w n s
  Boot.solve plan.pointer.pin.gen a.gen (parameter z) xs
    (word (width a z) (Roots.request m w n s t)) (Boot.accessible (run hf hc t xs) rfl)

theorem read_eq (t : Bool) (xs : List Bool) : readBit t xs hf hc =
    some ((net m w n s).eval xs (if t then result m w n s else flag m w n s)) :=
  Boot.solve_eq (run hf hc t xs)

/-- Execute the flag before using the value bit. The proof arguments are
    erased: the driver executes only Boot.next, not Dag.eval or decode. -/
def answer (xs : List Bool) (hf : plan.Encodes f (pack m w n s))
    (hc : plan.Gap c (pack m w n s)) : Option Bool :=
  if xs.length = tape m w n ∧ readBit false xs hf hc = some true then readBit true xs hf hc else none

theorem answer_eq (xs : List Bool) : answer xs hf hc = BooleanInput.OrderedPairs.value m w n s xs := by
  rw [← NamedGraph.solve_eq, answer, read_eq, read_eq, NamedGraph.solve]
  simp only [Bool.false_eq_true, ite_false, ite_true, Option.some.injEq]

#print axioms Plan.linked_uniform
#print axioms Plan.evaluate_tape
#print axioms run
#print axioms observe
#print axioms answer_eq

end Packet
end CCV.NamedCursor
