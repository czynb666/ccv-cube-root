import CCV.NamedCursor.Closure

namespace CCV.NamedCursor
open Replay NamedGraph IndexExpr Generator Sharing
open CCV.MuxCursor (Code)

namespace Plan

variable (P : Plan) (c : Code)

/-- The root gate records themselves require no assumption on the core,
    distinguishing address/record generation from evaluation of the cone. -/
theorem root_served (z : Nat) (target : Bool) :
    P.Served c z (Roots.address (P.M z) (P.W z) (P.N z) (P.S z) target) := by
  cases target with
  | false =>
    have h := P.connect_lt z (dataLen (P.M z) (P.W z) (P.N z)) (by unfold lanes; omega)
    exact P.served c (P.front_query c h)
  | true =>
    have h := (last_spec (channels (P.W z) (P.N z)) [] (Nat.zero_le _)).1
    exact P.tail_query c (z := z) h

theorem root_runs (z : Nat) (target : Bool) :
    let a := P.program c
    let j := Roots.address (P.M z) (P.W z) (P.N z) (P.S z) target
    GateRuns a.gen (parameter z) (a.width z) (a.space z) j ((P.family z).gate j) :=
  Answers.runs (P.root_served c z target)

theorem boot {z : Nat} (hz : z = tape (P.M z) (P.W z) (P.N z))
    (hc : P.Gap c z) (t : Bool) (xs : List Bool) :
    let m := P.M z
    let w := P.W z
    let n := P.N z
    let s := P.S z
    let a := P.program c
    let W := Bootstrap.width a Roots.selector P.degree z
    let init := Boot.start Roots.selector.pin.gen a.gen (parameter z) (word W (Roots.request m w n s t))
    let v := (net m w n s).eval xs (if t then result m w n s else flag m w n s)
    ∃ u, Run.iter (Boot.next (parameter z) xs) init u =
        some (.eval (final a.gen (word W (Roots.address m w n s t)) v)) ∧
      Run.peak (Boot.next (parameter z) xs) Boot.live init u ≤
        Bootstrap.work a Roots.selector P.degree z (limit m w n s) ∧
      Boot.workspace (parameter z) xs init u ≤
        Bootstrap.coefficient a Roots.selector P.degree 1 1 * Capacity.blocks s * sizeBits z^3 :=
  P.evaluate_tape P.encoder c hz (P.encodes z) hc t xs

end Plan

namespace Packet

variable {m w n s : Nat} {c : Code}

def program (c : Code) := plan.program c

/-- Equivalent local interface expressed in the original (unclipped)
    dimensions. The address submitted to `c` is not a shifted ID. -/
theorem remaining (m w n s : Nat) (c : Code) : plan.Gap c (pack m w n s) ↔
    let g := SeriesDag.Encoded.graph (bits m w n) (rows w n) m s
    ∀ i, i < g.size → ¬ MuxCursor.Linked.Known plan.shape (pack m w n s) i →
      c.Spec (pack m w n s) i (g.gate i) := by
  obtain ⟨hm,hw,hn,hs⟩ := decode m w n s
  unfold Plan.Gap
  rw [plan.shape_eq, Plan.middle, hm, hw, hn, hs, Clip.core_eq]
  rfl

theorem spec (hc : plan.Gap c (pack m w n s)) (i : Nat) (hi : i < (raw m w n s).size) :
    (program c).Spec (pack m w n s) i ((raw m w n s).gate i) := by
  rw [← raw_eq] at hi ⊢
  exact plan.spec c hc _ hi

theorem evaluate (hc : plan.Gap c (pack m w n s)) (t : Bool) (xs : List Bool) :
    Observed (program c) m w n s t xs
      ((net m w n s).eval xs (if t then result m w n s else flag m w n s)) :=
  observe (plan.encodes _) hc t xs

theorem historical (hc : plan.Gap c (pack m w n s))
    {b : Encoding.Extra.Named.Data m w n} {d : Encoding.Extra.Named.Task m w n}
    (h : Encoding.Extra.Named.decode s b = some d) :
    Observed (program c) m w n s false (List.ofFn b.bits) true ∧
    Observed (program c) m w n s true (List.ofFn b.bits) (d.state b.input d.time.val d.wire) := by
  have h₀ := evaluate hc false (List.ofFn b.bits)
  have h₁ := evaluate hc true (List.ofFn b.bits)
  rw [ite_eq_right (by decide : ¬ false = true), (flag_spec b s).2.mpr ⟨d,h⟩] at h₀
  rw [ite_eq_left rfl, (result_spec b s).2 d h] at h₁
  exact ⟨h₀,h₁⟩

def solve (hc : plan.Gap c (pack m w n s)) (xs : List Bool) :=
  answer xs (plan.encodes _) hc

theorem solve_eq (hc : plan.Gap c (pack m w n s)) (xs : List Bool) :
    solve hc xs = BooleanInput.OrderedPairs.value m w n s xs :=
  answer_eq (plan.encodes _) hc xs

theorem solve_iff (hc : plan.Gap c (pack m w n s)) (xs : List Bool) (v : Bool) :
    solve hc xs = some v ↔ ∃ (b : Encoding.Extra.Named.Data m w n) (d : Encoding.Extra.Named.Task m w n),
      xs = List.ofFn b.bits ∧ Encoding.Extra.Named.Reads b d ∧ Model.Named.count d.steps ≤ s ∧
      d.state b.input d.time.val d.wire = v := by
  rw [solve_eq, ← NamedGraph.solve_eq, NamedGraph.solve_iff]

#print axioms Plan.root_runs
#print axioms Plan.boot
#print axioms remaining
#print axioms spec
#print axioms evaluate
#print axioms historical
#print axioms solve_eq
#print axioms solve_iff

end Packet
end CCV.NamedCursor
