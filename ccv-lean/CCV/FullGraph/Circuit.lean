import CCV.FullGraph.Producer
import CCV.MixedGraph.Main

namespace CCV.FullGraph
open Sharing MixedSchedule
open MixedBridge (realTape integer_correct stepB stepN stepD loop)
open MixedInput (inputs ok circuit pin)
open Encoding.Extra.Mixed (Data execute)

def stride (e m P k : Nat) := cost e m P k + stepN P k
def length (e m P k : Nat) := stages P * stride e m P k
def offset (e m P k : Nat) := (circuit m P (k+1)).size + MixedBoot.cost m P (k+1) + length e m P k
def count (e m P k : Nat) := MixedBoot.cost m P (k+1) + (length e m P k + MixedOut.totalN P (k+1))

def duration (c m P k : Nat) := MixedBoot.delay m P (k+1) +
  stages P * (delay c m P k + stepD P k) + MixedOut.totalD P (k+1)
def limit (c m P k : Nat) := MixedGraph.baseDepth m P (k+1) + duration c m P k

variable {e c m P k a d : Nat} {v : Trace} {x : Bus} {panel : RowLayout.Grid}
  {b : Data m P (k+1)} (hn : 3 ≤ k+1)

def rounds (e m P k : Nat) (panel : RowLayout.Grid) (src : Bus) :=
  loop P k (produce e m P k panel) src (stages P)

theorem prefix_size (e m P k a t : Nat) (panel : RowLayout.Grid) (src : Bus) :
    (loop P k (produce e m P k panel) src t a).size = t * stride e m P k := by
  induction t with
  | zero => rw [Nat.zero_mul]; rfl
  | succ t ih =>
    rw [loop,Nat.succ_mul]
    simp only [seqB,ih,produce_size,MixedBridge.step_size,stride]

theorem rounds_size (e m P k a : Nat) (panel : RowLayout.Grid) (src : Bus) :
    (rounds e m P k panel src a).size = length e m P k := prefix_size ..

theorem rounds_spec (h : Budget e c) (ha : ok b = true)
    (hr : Rep v b.env a d (inputs m P (k+1)) id Words.Expr.var)
    (hy : Route.PanelWires v b.env a d b panel) (hx : Route.TapeWires v b.env a d (realTape hn b 0) x) :
    Spec v a (rounds e m P k panel x) (length e m P k) (fun out =>
      Route.TapeWires v b.env (a+length e m P k) (d+stages P*(delay c m P k+stepD P k))
        (realTape hn b (stages P)) out) := by
  have t := MixedBridge.loop_spec ha (Nat.le_refl (stages P)) (producer h hn ha hr hy) hx
  have he : MixedBridge.loopN P k (fun _ => cost e m P k) (stages P) = length e m P k :=
    (MixedBridge.loop_size (fun j src b => produce_size e m P k j b panel src)).symm.trans
      (rounds_size e m P k a panel x)
  rw [he] at t
  exact t

def body (e m P : Nat) : Build (MixedOut.Archive (k+1)) :=
  let y := pin m P (k+1)
  seqB (MixedBoot.bankB hn m P id) fun r => seqB (rounds e m P k y r) (MixedOut.outputB P k y)

def graph (e m P : Nat) := compile (circuit m P (k+1)) (body hn e m P)
def outputs (e m P : Nat) := (body hn e m P (circuit m P (k+1)).size).out

theorem body_size (e m P a : Nat) : (body hn e m P a).size = count e m P k := by
  simp only [body,seqB,MixedBoot.bank_size,rounds_size,MixedOut.output_size,count]

theorem graph_size (e m P : Nat) : (graph hn e m P).size = offset e m P k + MixedOut.totalN P (k+1) := by
  change (circuit m P (k+1)).size + (body hn e m P (circuit m P (k+1)).size).size = _
  rw [body_size,count,offset,← Nat.add_assoc,← Nat.add_assoc]

theorem body_spec (h : Budget e c) (ha : ok b = true)
    (hx : Rep v b.env a d (inputs m P (k+1)) id Words.Expr.var)
    (hy : Route.PanelWires v b.env a d b (pin m P (k+1))) :
    Spec v a (body hn e m P) (count e m P k)
      (MixedOut.Reports v b.env (a+count e m P k) (d+duration c m P k) b) := by
  dsimp only [body,count,duration]
  rw [← Nat.add_assoc a,← Nat.add_assoc (a+MixedBoot.cost m P (k+1)),← Nat.add_assoc d,← Nat.add_assoc d]
  refine Spec.seq (MixedBoot.bank_spec hn ha hx) ?_
  intro initial hi
  have hz := Nat.le_add_right a (MixedBoot.cost m P (k+1))
  have hd := Nat.le_add_right d (MixedBoot.delay m P (k+1))
  refine Spec.seq (rounds_spec hn h ha (hx.mono hz hd) (hy.mono hz hd) (x := initial) hi) ?_
  intro last hl
  exact MixedOut.execute_spec hn (integer_correct hn P) (hy.mono (by omega) (by omega)) hl (fun _ => rfl)

theorem graph_spec (h : Budget e c) (ha : ok b = true) :
    let C := circuit m P (k+1)
    let D := graph hn e m P
    Safe C.size (body hn e m P C.size) ∧
    (∀ j, j < count e m P k → D.gate (C.size+j) = (body hn e m P C.size).gate j) ∧
    MixedOut.Reports (dagTrace D (List.ofFn b.bits)) b.env D.size (limit c m P k) b (outputs hn e m P) := by
  intro C D
  obtain ⟨hx,hy⟩ := MixedGraph.input_wires b (body hn e m P C.size)
  obtain ⟨sz,hw,hg,ho⟩ := compile_spec (d := C) (p := body hn e m P) (x := List.ofFn b.bits)
    (body_spec hn h ha hx hy)
  change D.size = C.size + count e m P k at sz
  rw [← sz] at ho
  exact ⟨hw,hg,ho⟩

theorem physical (h : Budget e c) (m P : Nat) :
    let C := circuit m P (k+1)
    Safe C.size (body hn e m P C.size) ∧
    MixedGraph.Within (graph hn e m P) (limit c m P k) P (outputs hn e m P) := by
  obtain ⟨_,ha⟩ := MixedGraph.padding hn m P
  have g := graph_spec hn h ha
  exact ⟨g.1,MixedGraph.reports_bound g.2.2⟩

theorem flag (e : Nat) (b : Data m P (k+1)) :
    (graph hn e m P).eval (List.ofFn b.bits) (outputs hn e m P).flag = false ↔ execute b = none := by
  have h : (graph hn e m P).eval (List.ofFn b.bits) (outputs hn e m P).flag = ok b :=
    extend_eval_old (circuit m P (k+1)) (body hn e m P (circuit m P (k+1)).size)
      (List.ofFn b.bits) (MixedInput.flag_lt ..)
  rw [h,MixedInput.flag_reject]

#print axioms rounds_spec
#print axioms graph_size
#print axioms graph_spec
#print axioms physical
#print axioms flag

end CCV.FullGraph
