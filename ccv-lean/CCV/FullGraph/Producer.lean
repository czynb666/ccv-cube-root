import CCV.MixedGraph.Depth
import CCV.MixedDigits.Depth

namespace CCV.FullGraph
open MixedInput (inputs)
open MixedSchedule MixedBridge Sharing
open Encoding.Extra.Mixed (Data)
open Replay (sizeBits)

def allot (e m P k : Nat) := (inputs m P (k+1) + 2)^e
def latency (c m P k : Nat) := c * sizeBits (inputs m P (k+1))^3

structure Budget (e c : Nat) : Prop where
  size : ∀ m P k j, j ≤ stages P → MixedDigits.gates m P k j ≤ allot e m P k
  depth : ∀ m P k j, j ≤ stages P → MixedDigits.delay m P k j ≤ latency c m P k

theorem budget : ∃ e c, Budget e c := by
  obtain ⟨e,he⟩ := MixedDigits.gate_polynomial
  obtain ⟨c,hc⟩ := MixedDigits.output_depth
  refine ⟨e,c,⟨?_,?_⟩⟩
  · intro m P k j hj
    have h := he m P k j hj
    rw [MixedDigits.graph_size,MixedDigits.totalN] at h
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..)) h
  · intro m P k j hj
    exact Nat.le_trans (Nat.le_add_left ..) (hc m P k j hj)

/-- Allocate the same number of gates at every step, without assuming that
    the number of active gates is independent of the current scale. -/
def reserve {α : Type} (N : Nat) (f : Build α) : Build α := fun a =>
  let p := f a
  ⟨N,fun j => if j < p.size then p.gate j else .lit false,p.out⟩

theorem reserve_spec {α : Type} {f : Build α} {v : Trace} {a n N : Nat} {Q : α → Prop}
    (h : Spec v a f n Q) (hn : n ≤ N) : Spec v a (reserve N f) N Q := by
  intro g
  have hr : Reads v a (f a) n := by
    intro j hj hu
    have hq := g j (Nat.lt_of_lt_of_le hu hn) (Nat.lt_of_lt_of_le hu hn)
    simpa only [reserve,ite_eq_left hj] using hq
  obtain ⟨_,hs,ho⟩ := h hr
  refine ⟨rfl,?_,ho⟩
  intro j _
  simp only [reserve]
  split
  · exact hs j ‹_›
  · trivial

def produce (e m P k : Nat) (panel : RowLayout.Grid) : Producer := fun j src =>
  seqB (reserve (allot e m P k) (MixedDigits.generate m P k j id panel)) fun x =>
    Merge.combine (variables P (k+1)) (precision P k) (MixedInvRoute.routeN m P k) x
      (inverseB m P k id panel src)

def cost (e m P k : Nat) := allot e m P k +
  Merge.count (variables P (k+1)) (precision P k) (MixedInvRoute.routeN m P k)
def delay (c m P k : Nat) := latency c m P k + MixedBridge.produceD m P k

theorem produce_size (e m P k j a : Nat) (panel : RowLayout.Grid) (src : Bus) :
    (produce e m P k panel j src a).size = cost e m P k := rfl

variable {e c m P k j a d : Nat} {b : Data m P (k+1)} {v : Trace} {panel : RowLayout.Grid}

theorem static_spec (h : Budget e c) (ha : MixedInput.ok b = true) (hj : j ≤ stages P)
    (hr : Rep v b.env a d (inputs m P (k+1)) id Words.Expr.var)
    (hp : Route.PanelWires v b.env a d b panel) :
    Spec v a (reserve (allot e m P k) (MixedDigits.generate m P k j id panel)) (allot e m P k)
      (fun x => MixedClear.Inputs v b.env (a+allot e m P k) (d+latency c m P k+MixedStatic.staticD m P k)
        (variables P (k+1)) (precision P k) x (MixedStatic.staticSystem P k j (MixedInput.assembled b))) := by
  have hs := h.size m P k j hj
  apply (reserve_spec (MixedDigits.generate_spec ha hj hr hp) hs).map
  intro x hx
  exact hx.mono (Nat.add_le_add_left hs a) (Nat.le_trans (Nat.add_le_add_left (h.depth m P k j hj) d)
    (Nat.le_add_right ..))

theorem producer (h : Budget e c) (hn : 3 ≤ k+1) (ha : MixedInput.ok b = true)
    (hr : Rep v b.env a d (inputs m P (k+1)) id Words.Expr.var)
    (hy : Route.PanelWires v b.env a d b panel) :
    ProducerSpec hn b (produce e m P k panel) v b.env a d (delay c m P k) (fun _ => cost e m P k) := by
  intro j hj a' d' src he hd hf
  have hp := row_capacity ha
  have hh := old_stage hn (integer_correct hn P) ha (Nat.le_of_lt hj)
  have small := (coefficients (v := realTape hn b j) (Nat.le_of_lt hj) hp hh).2
  have hx := hr.mono he hd
  have hu := hy.mono he hd
  rw [produce,cost]
  refine Spec.seq (static_spec h ha (Nat.le_of_lt hj) hx hu) ?_
  intro x hstatic
  have h1 := Nat.le_add_right a' (allot e m P k)
  have h2 := Nat.le_trans (Nat.le_add_right d' (latency c m P k))
    (Nat.le_add_right _ (MixedStatic.staticD m P k))
  have hI := inverse_spec ha hj (hx.mono h1 h2) (hu.mono h1 h2) (hf.mono h1 h2)
  have hs := hstatic.mono (Nat.le_refl _) (Nat.le_add_right _ (MixedInvRoute.routeD m P k))
  unfold FractionsAt delay MixedBridge.produceD
  rw [← Nat.add_assoc a',← Nat.add_assoc d',← Nat.add_assoc (d'+latency c m P k),
    ← Nat.add_assoc (d'+latency c m P k)]
  exact Merge.combine_spec (fun _ hi => Merge.parts j (MixedInput.assembled b) (realTape hn b j) hi) small hs hI

#print axioms budget
#print axioms reserve_spec
#print axioms static_spec
#print axioms producer

end CCV.FullGraph
