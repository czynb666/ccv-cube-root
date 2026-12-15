import CCV.MixedStatic.Depth
import CCV.MixedInput.Front

namespace CCV.MixedStatic
open Sharing Words MixedSchedule MixedClear MixedSeries
open Encoding.Extra.Mixed (Data)
open MixedInput (inputs assembled ok circuit latency)
open MixedBridge (precision)

variable {m P k j z d : Nat} {v : Trace} {b : Data m P (k+1)} {raw : Bus}

def program (m P k j : Nat) (raw : Bus) : Build (System Port) :=
  seqB (MixedInput.frontB m P (k+1) raw) (staticB m P k j raw)

theorem program_size (m P k j z : Nat) (raw : Bus) :
    (program m P k j raw z).size = totalN m P k := by
  simp only [program, seqB, static_size]
  rfl

theorem program_out (m P k j z : Nat) (raw : Bus) :
    (program m P k j raw z).out = staticPorts m P k (z+MixedInput.cost m P (k+1)) := by
  simp only [program, seqB, static_out]
  rfl

theorem program_spec (hb : ok b = true) (hj : j ≤ stages P)
    (hr : Rep v b.env z d (inputs m P (k+1)) raw Expr.var) :
    Spec v z (program m P k j raw) (totalN m P k) fun out =>
      Inputs v b.env (z+totalN m P k) (d+totalD m P k) (variables P (k+1)) (precision P k)
        out (staticSystem P k j (assembled b)) := by
  rw [program, totalN, totalD, ← Nat.add_assoc z, ← Nat.add_assoc d]
  refine Spec.seq (MixedInput.front_spec (b := b) hr) ?_
  intro panel hp
  exact static_spec hb hj (hr.mono (Nat.le_add_right ..) (Nat.le_add_right ..)) hp

def attached (m P k j : Nat) := staticB m P k j id (MixedInput.pin m P (k+1))

/-- No panel, addresses of parents or numerical tape are external inputs. -/
def graph (m P k j : Nat) := compile (circuit m P (k+1)) (attached m P k j)
def ports (m P k : Nat) := staticPorts m P k (circuit m P (k+1)).size

theorem graph_size (m P k j : Nat) :
    (graph m P k j).size = inputs m P (k+1) + totalN m P k := by
  rw [graph, compile, extend_size, attached, static_size, totalN, ← Nat.add_assoc]
  rfl

private theorem front_wires (b : Data m P (k+1)) (j : Nat) :
    let A := circuit m P (k+1)
    let u := dagTrace (graph m P k j) (List.ofFn b.bits)
    Rep u b.env A.size (latency m P (k+1)) (inputs m P (k+1)) id Expr.var ∧
      Route.PanelWires u b.env A.size (latency m P (k+1)) b (MixedInput.pin m P (k+1)) := by
  let A := circuit m P (k+1)
  let u := dagTrace A (List.ofFn b.bits)
  let r := attached m P k j A.size
  have h := inputs_rep (inputs m P (k+1))
    ((MixedInput.plan m P (k+1)).build id (MixedInput.steps m P (k+1))) (List.ofFn b.bits)
  rw [MixedInput.input_eq] at h
  have hr : Rep u b.env A.size (latency m P (k+1)) (inputs m P (k+1)) id Expr.var :=
    h.mono (Nat.le_add_right _ (MixedInput.cost m P (k+1))) (Nat.zero_le _)
  have hp : Route.PanelWires u b.env A.size (latency m P (k+1)) b (MixedInput.pin m P (k+1)) := by
    intro i hi l hl
    have hj := MixedInput.pin_lt m (k+1) hi hl
    exact ⟨hj, rfl, Layers.all_depth _ (MixedInput.valid m P (k+1)) hj⟩
  exact ⟨hr.extend r, fun i hi l hl => (hp i hi l hl).extend r⟩

/-- The actual extension at every new address is the requested gate. No repair
    is needed, even for invalid descriptions or an out-of-schedule stage. -/
theorem graph_built (m P k j : Nat) :
    let A := circuit m P (k+1)
    let C := graph m P k j
    let r := attached m P k j A.size
    Safe A.size r ∧ (∀ i, i < staticN m P k → C.gate (A.size+i) = r.gate i) ∧
      ∀ i, i < C.size → C.depth i ≤ totalD m P k := by
  intro A C r
  let t : Data m P (k+1) := ⟨fun _ => false⟩
  obtain ⟨hr,hp⟩ := front_wires t j
  obtain ⟨hs,hv,hg,hd⟩ := compile_spec (d := A) (p := attached m P k j) (x := List.ofFn t.bits)
    (static_all hr hp j)
  refine ⟨hv,hg,?_⟩
  intro i hi
  by_cases he : i < A.size
  · rw [show C.depth i = A.depth i from extend_depth_old A r he]
    exact Nat.le_trans (Layers.all_depth _ (MixedInput.valid m P (k+1)) he) (Nat.le_add_right _ _)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt he)
  have hu : A.size+u < A.size+staticN m P k := Nat.lt_of_lt_of_eq hi hs
  exact hd u (Nat.lt_of_add_lt_add_left hu)

theorem graph_spec (hb : ok b = true) (hj : j ≤ stages P) :
    let C := graph m P k j
    Inputs (dagTrace C (List.ofFn b.bits)) b.env C.size (totalD m P k)
      (variables P (k+1)) (precision P k) (ports m P k) (staticSystem P k j (assembled b)) := by
  let A := circuit m P (k+1)
  obtain ⟨hr,hp⟩ := front_wires b j
  obtain ⟨hs,_,_,hout⟩ := compile_spec (d := A) (p := attached m P k j) (x := List.ofFn b.bits)
    (static_spec hb hj hr hp)
  rw [attached, static_out, ← hs] at hout
  exact hout

theorem graph_bit (hb : ok b = true) (hj : j ≤ stages P) {p l : Nat} {F : Field}
    (hp : p < variables P (k+1)) (hf : F.InRange (variables P (k+1)))
    (den : Bool) (hl : l < precision P k + 2) :
    let C := graph m P k j
    let a := address (ports m P k) p F den l
    a < C.size ∧ C.depth a ≤ totalD m P k ∧
      C.eval (List.ofFn b.bits) a = digit (precision P k)
        (F.read (staticSystem P k j (assembled b)) p) den l := by
  have h := address_bit (graph_spec hb hj) hp hf den hl
  exact ⟨h.lt,h.depth,h.eval⟩

theorem graph_resources : ∃ e, ∀ m P k j,
    let C := graph m P k j
    let L := inputs m P (k+1)
    C.inputs = L ∧ C.size ≤ (L+2)^e ∧
      ∀ i, i < C.size → C.depth i ≤ 1440 * Replay.sizeBits L ^ 2 := by
  obtain ⟨e,he⟩ := polynomial
  refine ⟨e,fun m P k j => ⟨rfl, ?_, fun i hi =>
    Nat.le_trans ((graph_built m P k j).2.2 i hi) (totalD_log2 m P k)⟩⟩
  rw [graph_size]
  exact he m P k

#print axioms program_size
#print axioms program_out
#print axioms program_spec
#print axioms graph_size
#print axioms graph_built
#print axioms graph_spec
#print axioms graph_bit
#print axioms graph_resources

end CCV.MixedStatic
