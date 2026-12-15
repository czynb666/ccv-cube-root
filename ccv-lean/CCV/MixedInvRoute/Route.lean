import CCV.MixedInvRoute.Empty
import CCV.MixedInvRoute.Kernel
import CCV.MixedProbe.Probe

namespace CCV.MixedInvRoute
open Sharing MixedSchedule
open Encoding.Extra.Mixed (Data)
open MixedBridge (precision realTape)
open MixedInput (inputs ok)
open MixedClear (Entry Port)

/-- For an inverse it suffices to probe at two coincident positions. -/
def flagB (m P k i : Nat) (q : Col) (raw : Bus) (panel : RowLayout.Grid) : Build Nat :=
  MixedProbe.probeB m P i (0 : Fin (k+1)) 0 (hit (q.parent (pad P) k)) raw panel

def routeB (m P k t i c : Nat) (q : Col) (raw : Bus) (panel : RowLayout.Grid) (src : Bus) :
    Build Port :=
  if P = 0 then emptyB else
    seqB (flagB m P k i q raw panel) fun flag => kernelB P k t i c q flag src

def routeN (m P k : Nat) := if P = 0 then 2 else MixedProbe.cost m P (k+1) + kernelN P k
def routeD (m P k : Nat) := if P = 0 then 0 else MixedProbe.delay m P (k+1) + kernelD P k

def routeOut (m P k s : Nat) :=
  if P = 0 then emptyOut s else kernelOut P k (s+MixedProbe.cost m P (k+1))

theorem flag_size (m P k i : Nat) (q : Col) (raw : Bus) (panel : RowLayout.Grid) (s : Nat) :
    (flagB m P k i q raw panel s).size = MixedProbe.cost m P (k+1) := rfl

@[simp] theorem route_size (m P k t i c : Nat) (q : Col) (raw : Bus) (panel : RowLayout.Grid)
    (src : Bus) (s : Nat) :
    (routeB m P k t i c q raw panel src s).size = routeN m P k := by
  rw [routeB, routeN]
  split
  · exact empty_size s
  · simp only [seqB, flag_size, kernel_size]

theorem route_out (m P k t i c : Nat) (q : Col) (raw : Bus) (panel : RowLayout.Grid)
    (src : Bus) (s : Nat) :
    (routeB m P k t i c q raw panel src s).out = routeOut m P k s := by
  rw [routeB, routeOut]
  split
  · exact empty_out s
  · simp only [seqB, flag_size, kernel_out]

variable {m P k s d j : Nat} {v : Trace} {raw src : Bus} {panel : RowLayout.Grid}
  {b : Data m P (k+1)}

theorem routeOut_bounds (m P k s : Nat) {l : Nat} (hl : l < precision P k + 2) :
    let o := routeOut m P k s
    s ≤ o.num l ∧ o.num l < s+routeN m P k ∧ s ≤ o.den l ∧ o.den l < s+routeN m P k := by
  dsimp only [routeOut, routeN]
  split
  · simp only [emptyOut, treeUnit]; split <;> omega
  · obtain ⟨h1,h2,h3,h4⟩ := maskRoot_bounds (precision P k)
      (s+MixedProbe.cost m P (k+1)+safeN P k+MixedKernel.stageN P k) hl
    unfold kernelOut kernelN maskN at *
    omega

theorem flag_spec (ha : ok b = true) (hr : Rep v b.env s d (inputs m P (k+1)) raw Words.Expr.var)
    (hp : Route.PanelWires v b.env s d b panel) (i : Nat) (q : Col) :
    Spec v s (flagB m P k i q raw panel) (MixedProbe.cost m P (k+1)) (fun x =>
      Bit v b.env (s+MixedProbe.cost m P (k+1)) (d+MixedProbe.delay m P (k+1)) x
        (.lit (active b i q))) :=
  MixedProbe.probe_spec ha (hit_local (q.parent (pad P) k) 0 0) hr hp i

/-- One A or ordered Q column, with no promise on the queried row or columns.
    The only numerical input is a signed tape of the old stage. -/
theorem route_spec (hn : 3 ≤ k+1) (ha : ok b = true) (hj : j ≤ stages P)
    (hr : Rep v b.env s d (inputs m P (k+1)) raw Words.Expr.var)
    (hp : Route.PanelWires v b.env s d b panel)
    (hf : Route.TapeWires v b.env s d (realTape hn b j) src) (t i c : Nat) (q : Col) :
    Spec v s (routeB m P k t i c q raw panel src) (routeN m P k) (fun x =>
      Entry v b.env (s+routeN m P k) (d+routeD m P k) (precision P k) x (target hn b j t i c q)) := by
  rw [routeB, routeN, routeD]
  split
  next h =>
    subst P
    rw [target_empty]
    exact empty_spec
  next =>
    rw [← Nat.add_assoc s, ← Nat.add_assoc d]
    refine Spec.seq (flag_spec ha hr hp i q) ?_
    intro flag hbit
    exact kernel_spec hn ha hj (fun x => (hf x).mono (Nat.le_add_right ..) (Nat.le_add_right ..)) hbit t c

#print axioms flag_spec
#print axioms route_size
#print axioms route_out
#print axioms routeOut_bounds
#print axioms route_spec

end CCV.MixedInvRoute
