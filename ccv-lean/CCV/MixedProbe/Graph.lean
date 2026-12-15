import CCV.MixedProbe.Depth

namespace CCV.MixedProbe

open Words Sharing Encoding.Extra.Mixed
open MixedInput (inputs circuit height latency ok assembled)
open MixedSchedule.Route (PanelWires)
open Replay (sizeBits)

variable {m n N k : Nat} {b : Data m n (k+1)} {x y : Fin (k+1)} {f : Test k}

/-- Optional closed circuit. The panel is built once by `MixedInput.circuit`;
    the patch reads its actual pins and the unchanged input prefix. -/
def attached (m n i : Nat) (x y : Fin (k+1)) (f : Test k) :=
  probeB m n i x y f id (MixedInput.pin m n (k+1))

def graph (m n i : Nat) (x y : Fin (k+1)) (f : Test k) : Replay.Dag :=
  compile (circuit m n (k+1)) (attached m n i x y f)

def pin (m n N : Nat) := root (circuit m n N).size (height m n N)

theorem graph_size (m n i : Nat) (x y : Fin (k+1)) (f : Test k) :
    (graph m n i x y f).size = (circuit m n (k+1)).size + cost m n (k+1) := rfl

private theorem prefix_wires (b : Data m n N) (p : Pack Nat) :
    let A := circuit m n N
    let v := dagTrace (Sharing.extend A p) (List.ofFn b.bits)
    Rep v b.env A.size (latency m n N) (inputs m n N) id Expr.var ∧
      PanelWires v b.env A.size (latency m n N) b (MixedInput.pin m n N) := by
  let A := circuit m n N
  let u := dagTrace A (List.ofFn b.bits)
  have h := inputs_rep (inputs m n N) ((MixedInput.plan m n N).build id (MixedInput.steps m n N))
    (List.ofFn b.bits)
  rw [MixedInput.input_eq] at h
  have hr : Rep u b.env A.size (latency m n N) (inputs m n N) id Expr.var :=
    h.mono (Nat.le_add_right _ (MixedInput.cost m n N)) (Nat.zero_le _)
  have hp : PanelWires u b.env A.size (latency m n N) b (MixedInput.pin m n N) := by
    intro i hi j hj
    have hl := MixedInput.pin_lt m N hi hj
    exact ⟨hl, rfl, Layers.all_depth _ (MixedInput.valid m n N) hl⟩
  exact ⟨hr.extend p, fun i hi j hj => (hp i hi j hj).extend p⟩

theorem graph_spec (b : Data m n (k+1)) (i : Nat) (x y : Fin (k+1)) (f : Test k) :
    let A := circuit m n (k+1)
    let C := graph m n i x y f
    let p := attached m n i x y f A.size
    Safe A.size p ∧
    (∀ j, j < cost m n (k+1) → C.gate (A.size+j) = p.gate j ∧
      C.depth (A.size+j) ≤ latency m n (k+1) + delay m n (k+1)) ∧
    (ok b = true → Locality x y f → C.eval (List.ofFn b.bits) (pin m n (k+1)) =
      f (assembled b)[i]?) := by
  let A := circuit m n (k+1)
  let B := attached m n i x y f
  obtain ⟨hr,hp⟩ := prefix_wires b (B A.size)
  obtain ⟨_,hs,hg,c,hc,he⟩ := compile_spec (d := A) (p := B) (x := List.ofFn b.bits)
    (probe_total hr hp i x y f)
  have hd := probe_all_depth (i := i) (x := x) (y := y) (f := f) hr hp
    (extend_exec A (B A.size) (List.ofFn b.bits))
  exact ⟨hs, fun j hj => ⟨hg j hj, hd j hj⟩, fun hb hf => hc.eval.trans (he hb hf)⟩

theorem graph_eval (hb : ok b = true) (hf : Locality x y f) (i : Nat) :
    (graph m n i x y f).eval (List.ofFn b.bits) (pin m n (k+1)) = f (assembled b)[i]? :=
  (graph_spec b i x y f).2.2 hb hf

set_option exponentiation.threshold 640 in
theorem graph_resources (m n i : Nat) (x y : Fin (k+1)) (f : Test k) :
    let C := graph m n i x y f
    let L := inputs m n (k+1)
    C.inputs = L ∧ C.size ≤ (L+2)^613 ∧ pin m n (k+1) < C.size ∧
      ∀ j, j < C.size → C.depth j ≤ 1152 * sizeBits L ^ 2 + 288 * sizeBits L := by
  intro C L
  let A := circuit m n (k+1)
  have hs : C.size = A.size + cost m n (k+1) := graph_size ..
  have hd := delay_le m n (k+1)
  refine ⟨rfl, ?_, root_lt _ _, ?_⟩
  · have hf : A.size ≤ (L+2)^612 := MixedInput.budget_poly m n (k+1)
    rw [hs, Nat.pow_succ _ 612]
    refine Nat.le_trans (Nat.add_le_add hf (cost_le m n (k+1))) ?_
    rw [← Nat.mul_two]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left 2 L)
  intro j hj
  have hl := MixedInput.latency_le m n (k+1)
  refine Nat.le_trans ?_ (Nat.add_le_add hl hd)
  by_cases old : j < A.size
  · rw [show C.depth j = A.depth j from extend_depth_old A _ old]
    exact Nat.le_trans (Layers.all_depth _ (MixedInput.valid m n (k+1)) old) (Nat.le_add_right _ _)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt old)
  let t : Data m n (k+1) := ⟨fun _ => false⟩
  exact ((graph_spec t i x y f).2.1 u (by omega)).2

#print axioms graph_size
#print axioms graph_spec
#print axioms graph_eval
#print axioms graph_resources

end CCV.MixedProbe
