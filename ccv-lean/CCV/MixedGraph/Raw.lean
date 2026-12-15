import CCV.MixedBridge.Produce
import CCV.MixedBoot.Graph
import CCV.MixedOut.Build
import CCV.MixedOut.Read

namespace CCV.MixedGraph
open Sharing MixedSchedule MixedBridge
open Encoding.Extra.Mixed (Data execute)
open MixedInput (inputs circuit ok)

variable {m P k a d : Nat} (hn : 3 ≤ k+1)

def body (m P : Nat) : Build (MixedOut.Archive (k+1)) :=
  let panel := MixedInput.pin m P (k+1)
  seqB (MixedBoot.bankB hn m P id) fun initial =>
  seqB (roundsB m P k id panel initial) (MixedOut.outputB P k panel)

def gates (m P k : Nat) := MixedBoot.cost m P (k+1) + (roundsN m P k + MixedOut.totalN P (k+1))
def delay (m P k : Nat) := MixedBoot.delay m P (k+1) + roundsD m P k + MixedOut.totalD P (k+1)
def baseDepth (m P N : Nat) := 1152 * Replay.sizeBits (inputs m P N)^2
def limit (m P k : Nat) := baseDepth m P (k+1) + delay m P k

/-- No input values occur in these definitions. Only the shape and the
    atom count proof are used to build the shared graph. -/
def graph (m P : Nat) := compile (circuit m P (k+1)) (body hn m P)
def outputs (m P : Nat) := (body hn m P (circuit m P (k+1)).size).out

theorem body_size (m P a : Nat) : (body hn m P a).size = gates m P k := by
  simp only [body,seqB, MixedBoot.bank_size,rounds_size,MixedOut.output_size,gates]

theorem graph_size (m P : Nat) : (graph hn m P).inputs = inputs m P (k+1) ∧
    (graph hn m P).size = inputs m P (k+1) + MixedInput.cost m P (k+1) + gates m P k :=
  ⟨rfl,congrArg ((circuit m P (k+1)).size + ·) (body_size hn _ _ _)⟩

variable {b : Data m P (k+1)} {v : Trace}

theorem body_spec (ha : ok b = true)
    (hx : Rep v b.env a d (inputs m P (k+1)) id Words.Expr.var)
    (hy : Route.PanelWires v b.env a d b (MixedInput.pin m P (k+1))) :
    Spec v a (body hn m P) (gates m P k)
      (MixedOut.Reports v b.env (a+gates m P k) (d+delay m P k) b) := by
  dsimp only [body,gates,delay]
  rw [← Nat.add_assoc a, ← Nat.add_assoc (a+MixedBoot.cost m P (k+1)),
    ← Nat.add_assoc d, ← Nat.add_assoc d]
  refine Spec.seq (MixedBoot.bank_spec hn ha hx) ?_
  intro initial hi
  have hz := Nat.le_add_right a (MixedBoot.cost m P (k+1))
  have hd := Nat.le_add_right d (MixedBoot.delay m P (k+1))
  have h0 : Route.TapeWires v b.env _ _ (realTape hn b 0) initial := hi
  refine Spec.seq (rounds_spec ha (hx.mono hz hd) (hy.mono hz hd) h0) ?_
  intro last hl
  exact MixedOut.execute_spec hn (integer_correct hn P) (hy.mono (by omega) (by omega)) hl (fun _ => rfl)

theorem input_wires {α : Type} (b : Data m P (k+1)) (p : Pack α) :
    let C := circuit m P (k+1)
    let T := dagTrace (Sharing.extend C p) (List.ofFn b.bits)
    Rep T b.env C.size (baseDepth m P (k+1)) (inputs m P (k+1)) id Words.Expr.var ∧
    Route.PanelWires T b.env C.size (baseDepth m P (k+1)) b (MixedInput.pin m P (k+1)) := by
  intro C T
  have hx := inputs_rep (inputs m P (k+1))
    ((MixedInput.plan m P (k+1)).build id (MixedInput.steps m P (k+1))) (List.ofFn b.bits)
  rw [MixedInput.input_eq] at hx
  have he : inputs m P (k+1) ≤ C.size := Nat.le_add_right _ _
  have hx' : Rep (dagTrace C (List.ofFn b.bits)) b.env C.size (baseDepth m P (k+1))
      (inputs m P (k+1)) id Words.Expr.var := hx.mono he (Nat.zero_le _)
  refine ⟨hx'.extend p,?_⟩
  intro i hi j hj
  have hp := MixedInput.pin_lt m (k+1) hi hj
  have hd := ((MixedInput.resources m P (k+1)).2.2.2 _ hp).1
  refine ⟨hp,extend_eval_old C p _ hp,?_⟩
  exact Nat.le_trans (Nat.le_of_eq (extend_depth_old C p hp)) hd

theorem graph_spec (ha : ok b = true) :
    let C := circuit m P (k+1)
    let D := graph hn m P
    Safe C.size (body hn m P C.size) ∧
    (∀ i, i < gates m P k → D.gate (C.size+i) = (body hn m P C.size).gate i) ∧
    MixedOut.Reports (dagTrace D (List.ofFn b.bits)) b.env D.size (limit m P k) b (outputs hn m P) := by
  intro C D
  obtain ⟨hx,hy⟩ := input_wires b (body hn m P C.size)
  obtain ⟨sz,hw,hg,ho⟩ := compile_spec (d := C) (p := body hn m P) (x := List.ofFn b.bits)
    (body_spec hn ha hx hy)
  change D.size = C.size + gates m P k at sz
  rw [← sz] at ho
  exact ⟨hw,hg,ho⟩

/-- Legal input data are only needed to compute the numerical words.
    The rejection flag is an unchanged gate in the independent front end. -/
theorem flag_eq (b : Data m P (k+1)) :
    (graph hn m P).eval (List.ofFn b.bits) (outputs hn m P).flag = ok b :=
  extend_eval_old (circuit m P (k+1)) (body hn m P (circuit m P (k+1)).size)
    (List.ofFn b.bits) (MixedInput.flag_lt ..)

private theorem dag_value (D : Replay.Dag) (xs : List Bool) : D.eval xs = (dagTrace D xs).val := rfl

private theorem no_answer {N : Nat} (a : MixedOut.Archive N) (P : Nat) (v : Env)
    (h : v a.flag = false) : a.result P v = none := by simp [MixedOut.Archive.result,h]

theorem raw_result (b : Data m P (k+1)) :
    (outputs hn m P).result P ((graph hn m P).eval (List.ofFn b.bits)) = (execute b).map Model.Store.out := by
  cases ha : ok b with
  | true => rw [dag_value]; exact MixedOut.Reports.read (graph_spec hn ha).2.2
  | false =>
    rw [(MixedInput.flag_reject b).mp ha,Option.map_none]
    exact no_answer _ _ _ ((flag_eq hn b).trans ha)

#print axioms body_size
#print axioms body_spec
#print axioms graph_spec
#print axioms flag_eq
#print axioms raw_result

end CCV.MixedGraph
