import CCV.MixedBridge.Merge
import CCV.MixedStatic.Compile
import CCV.MixedInvRoute.Route

namespace CCV.MixedBridge
open Sharing MixedSchedule
open MixedInvRoute (Col routeB routeN routeD)
open MixedStatic (staticB staticN staticD)
open MixedInput (assembled inputs)
open Encoding.Extra.Mixed (Data)

def inverseB (m P k : Nat) (raw : Bus) (panel : RowLayout.Grid) (src : Bus) : Merge.Emit :=
  fun i q => MixedTensor.onFlat (pad P) k
    (fun t r c => routeB m P k t r c q raw panel src) i

def produce (m P k : Nat) (raw : Bus) (panel : RowLayout.Grid) : Producer := fun j src =>
  seqB (staticB m P k j raw panel) fun x =>
    Merge.combine (variables P (k+1)) (precision P k) (routeN m P k) x (inverseB m P k raw panel src)

def produceN (m P k : Nat) := staticN m P k +
  Merge.count (variables P (k+1)) (precision P k) (routeN m P k)

def produceD (m P k : Nat) := staticD m P k + routeD m P k + MixedCoefficients.Ports.plusD (precision P k)

theorem produce_size (m P k j a : Nat) (raw src : Bus) (panel : RowLayout.Grid) :
    (produce m P k raw panel j src a).size = produceN m P k := by
  simp only [produce,seqB,Merge.combine_size,MixedStatic.static_size,produceN]

variable {m P k j a d : Nat} {b : Data m P (k+1)} {hn : 3 ≤ k+1}
  {u : Trace} {raw src : Bus} {panel : RowLayout.Grid}

theorem delta_target (hn : 3 ≤ k+1) (b : Data m P (k+1)) (j i : Nat) (q : Col) :
    q.read (Merge.delta P k j (assembled b) (realTape hn b j) i) =
      MixedTensor.onFlat (pad P) k (fun t r c => MixedInvRoute.target hn b j t r c q) i := by
  unfold Merge.delta MixedTensor.onFlat MixedInvRoute.target
  dsimp only
  generalize (assembled b)[i % (pad P * (k+1)) / (k+1)]? = y
  cases y with
  | none => cases q <;> rfl
  | some v =>
    cases v with
    | un o p => cases o <;> cases q <;> rfl
    | _ => cases q <;> rfl

theorem inverse_spec (ha : MixedInput.ok b = true) (hj : j < stages P)
    (hr : Rep u b.env a d (inputs m P (k+1)) raw Words.Expr.var)
    (hy : Route.PanelWires u b.env a d b panel) (hf : Route.TapeWires u b.env a d (realTape hn b j) src) :
    Merge.Emits u b.env a (d+routeD m P k) (variables P (k+1)) (precision P k) (routeN m P k)
      (inverseB m P k raw panel src) (Merge.delta P k j (assembled b) (realTape hn b j)) := by
  intro i _ q a' he
  rw [delta_target]
  exact MixedInvRoute.route_spec hn ha (Nat.le_of_lt hj) (hr.mono he (Nat.le_refl _))
    (hy.mono he (Nat.le_refl _)) (hf.mono he (Nat.le_refl _)) _ _ _ q

theorem producer (hn : 3 ≤ k+1) (ha : MixedInput.ok b = true)
    (hr : Rep u b.env a d (inputs m P (k+1)) raw Words.Expr.var)
    (hy : Route.PanelWires u b.env a d b panel) :
    ProducerSpec hn b (produce m P k raw panel) u b.env a d (produceD m P k) (fun _ => produceN m P k) := by
  intro j hj a' d' src he hd hf
  have hp := row_capacity ha
  have hh := old_stage hn (integer_correct hn P) ha (Nat.le_of_lt hj)
  have small := (coefficients (v := realTape hn b j) (Nat.le_of_lt hj) hp hh).2
  have hx := hr.mono he hd
  have hu := hy.mono he hd
  rw [produce,produceN]
  refine Spec.seq (MixedStatic.static_spec ha (Nat.le_of_lt hj) hx hu) ?_
  intro x hstatic
  have h1 := Nat.le_add_right a' (staticN m P k)
  have h2 := Nat.le_add_right d' (staticD m P k)
  have hI := inverse_spec ha hj (hx.mono h1 h2) (hu.mono h1 h2) (hf.mono h1 h2)
  have hs := hstatic.mono (Nat.le_refl _) (Nat.le_add_right _ (routeD m P k))
  unfold FractionsAt produceD
  rw [← Nat.add_assoc a', ← Nat.add_assoc d', ← Nat.add_assoc d']
  exact Merge.combine_spec (fun _ hi => Merge.parts j (assembled b) (realTape hn b j) hi) small hs hI

def roundsB (m P k : Nat) (raw : Bus) (panel : RowLayout.Grid) (src : Bus) :=
  loop P k (produce m P k raw panel) src (stages P)

def roundsN (m P k : Nat) := stages P * (produceN m P k + stepN P k)
def roundsD (m P k : Nat) := stages P * (produceD m P k + stepD P k)

private theorem fixed_count (P k N j : Nat) :
    loopN P k (fun _ => N) j = j * (N + stepN P k) := by
  induction j with
  | zero => rw [loopN,Nat.zero_mul]
  | succ j ih => rw [loopN,ih,Nat.succ_mul]

theorem rounds_size (m P k a : Nat) (raw src : Bus) (panel : RowLayout.Grid) :
    (roundsB m P k raw panel src a).size = roundsN m P k := by
  rw [roundsB, loop_size (N := fun _ => produceN m P k) (fun j p a => produce_size m P k j a raw p panel),
    fixed_count,roundsN]

theorem rounds_spec (ha : MixedInput.ok b = true)
    (hr : Rep u b.env a d (inputs m P (k+1)) raw Words.Expr.var)
    (hy : Route.PanelWires u b.env a d b panel)
    (hf : Route.TapeWires u b.env a d (realTape hn b 0) src) :
    Spec u a (roundsB m P k raw panel src) (roundsN m P k) (fun out =>
      Route.TapeWires u b.env (a+roundsN m P k) (d+roundsD m P k) (realTape hn b (stages P)) out) := by
  have h := loop_spec ha (Nat.le_refl (stages P)) (producer hn ha hr hy) hf
  rw [fixed_count] at h
  exact h

#print axioms delta_target
#print axioms inverse_spec
#print axioms producer
#print axioms rounds_size
#print axioms rounds_spec

end CCV.MixedBridge
