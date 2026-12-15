import CCV.MixedRoots.Selector

namespace CCV.MixedRoots
open Encoding.Extra.Mixed (Data execute)

variable {m P N k : Nat}

theorem Root.within {C : Replay.Dag} {h : Nat} {a : MixedOut.Archive N}
    (q : Root P N) (ha : MixedGraph.Within C h P a) :
    q.locate a < C.size ∧ C.depth (q.locate a) ≤ h := by
  cases q with
  | flag => exact ha.1
  | kind i t => exact (ha.2 i i.isLt).1 t
  | value i x => exact (ha.2 i i.isLt).2 x

theorem Root.rewire (q : Root P N) (a : MixedOut.Archive N) (f : Nat → Nat) :
    q.locate (MixedGraph.rewire a f) = f (q.locate a) := by cases q <;> rfl

/-- The physical ID is in the original DAG, not in the replicated layers.
    Its bit agrees with the designated copy even on malformed inputs. -/
theorem visible (hn : 3 ≤ k+1) (m : Nat) (q : Root P (k+1)) :
    let C := MixedGraph.graph hn m P
    let u := q.locate (MixedGraph.outputs hn m P)
    u < C.size ∧ C.depth u ≤ MixedGraph.limit m P k ∧
      ∀ xs, C.eval xs u = (MixedGraph.net hn m P).eval xs (q.locate (MixedGraph.pins hn m P)) := by
  intro C u
  obtain ⟨hu,hd⟩ := q.within (MixedGraph.output_bounds hn m P)
  refine ⟨hu,hd,fun xs => ?_⟩
  rw [MixedGraph.pins, Root.rewire]
  exact ((BooleanGraph.pin_spec C hu hd).2 xs).symm

def Root.Matches (s : Model.Store (Model.Val N)) : Root P N → Prop
  | .flag => True
  | .kind i t => (s.out i).map Model.Val.kind = t
  | .value i x => s.out i = x

private theorem wired (q : Root P N) {v : Sharing.Trace} {a : MixedOut.Archive N}
    {ρ : Sharing.Env} {z d : Nat} {s : Model.Store (Model.Val N)}
    (h : MixedOut.ArchiveWires v ρ z d P true s.out a) : v.val (q.locate a) = true ↔ q.Matches s := by
  cases q with
  | flag => exact iff_true_intro h.flag.eval
  | kind i t => exact (h.port i i.isLt).kind_iff t
  | value i x => exact (h.port i i.isLt).value_iff x

private theorem trace_val (C : Replay.Dag) (xs : List Bool) :
    C.eval xs = (Sharing.dagTrace C xs).val := rfl

theorem accepted (hn : 3 ≤ k+1) (q : Root P (k+1)) {b : Data m P (k+1)}
    {s : Model.Store (Model.Val (k+1))} (hs : execute b = some s) :
    (MixedGraph.graph hn m P).eval (List.ofFn b.bits) (q.locate (MixedGraph.outputs hn m P)) = true ↔
      q.Matches s := by
  have ha : MixedInput.ok b = true := by
    cases he : MixedInput.ok b with
    | true => rfl
    | false => rw [(MixedInput.flag_reject b).mp he] at hs; contradiction
  rw [trace_val]
  exact wired q ((MixedGraph.graph_spec hn ha).2.2.accepted hs)

/-- On rejection no promise on the numerical rows is needed. This statement
    concerns the graph bits at the returned addresses, not machine outputs. -/
theorem observed (hn : 3 ≤ k+1) (b : Data m P (k+1)) (q : Root P (k+1)) :
    let v := (MixedGraph.graph hn m P).eval (List.ofFn b.bits)
    let a := MixedGraph.outputs hn m P
    (v a.flag && v (q.locate a)) = true ↔ ∃ s, execute b = some s ∧ q.Matches s := by
  dsimp only
  cases hs : execute b with
  | none => simp [MixedGraph.flag_eq, (MixedInput.flag_reject b).mpr hs]
  | some s =>
    have hf := (accepted hn (.flag (P := P)) hs).mpr trivial
    change (MixedGraph.graph hn m P).eval (List.ofFn b.bits) (MixedGraph.outputs hn m P).flag = true at hf
    simp only [Bool.and_eq_true, hf, true_and, accepted hn q hs, Option.some.injEq, exists_eq_left']

theorem selected_bits (hn : 3 ≤ k+1) (b : Data m P (k+1)) (q : Root P (k+1)) :
    let v := (MixedGraph.graph hn m P).eval (List.ofFn b.bits)
    let addr := fun r : Root P (k+1) => IndexExpr.Expr.eval (scale m P (k+1))
      (IndexExpr.arg ((Request.output r).code m)) selector
    (v (addr .flag) && v (addr q)) = true ↔ ∃ s, execute b = some s ∧ q.Matches s := by
  dsimp only
  rw [eval_output hn, eval_output hn]
  exact observed hn b q

#print axioms visible
#print axioms accepted
#print axioms observed
#print axioms selected_bits

end CCV.MixedRoots
