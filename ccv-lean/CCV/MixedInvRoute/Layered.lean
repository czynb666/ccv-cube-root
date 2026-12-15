import CCV.MixedInvRoute.Graph
import CCV.MixedKernel.Layered
import CCV.MixedOut.Layered

namespace CCV.MixedInvRoute
open Sharing MixedSchedule MixedSeries
open BooleanGraph (bounded bounded_depth pin)
open MixedBridge (realTape precision entries)
open MixedInput (assembled inputs ok)
open MixedClear (Inputs Entry Port)
open MixedOut.Standalone (arity pins)
open MixedKernel (observe read_entry)
open Encoding.Extra.Mixed (Data)
open Replay (Dag sizeBits)

def remapPort (f : Nat → Nat) (o : Port) : Port := ⟨f ∘ o.num, f ∘ o.den⟩

def remap (f : Nat → Nat) (o : System Port) : System Port :=
  ⟨fun p => remapPort f (o.u p), fun p r => remapPort f (o.A p r),
    fun p r l => remapPort f (o.Q p r l)⟩

variable {G : Dag} {xs : List Bool} {ρ : Env} {d B n : Nat}

theorem layer_entry {o : Port} {q : Fraction} (h : Entry (dagTrace G xs) ρ G.size d B o q) :
    Entry (dagTrace (bounded G d) xs) ρ (bounded G d).size d B (remapPort (pin G d) o) q := by
  obtain ⟨f,hf,ef⟩ := h.num
  obtain ⟨g,hg,eg⟩ := h.den
  exact ⟨⟨f,fun i hi => MixedOut.layer_bit (hf i hi),ef⟩,
    ⟨g,fun i hi => MixedOut.layer_bit (hg i hi),eg⟩,h.pos⟩

theorem layer_inputs {o : System Port} {R : System Fraction}
    (h : Inputs (dagTrace G xs) ρ G.size d n B o R) :
    Inputs (dagTrace (bounded G d) xs) ρ (bounded G d).size d n B (remap (pin G d) o) R :=
  ⟨fun p hp => layer_entry (h.u p hp), fun p hp r hr => layer_entry (h.A p hp r hr),
    fun p hp r hr l hl => layer_entry (h.Q p hp r hr l hl)⟩

def layered (m P k : Nat) := bounded (graph m P k) (programD m P k)
def outlets (m P k : Nat) := remap (pin (graph m P k) (programD m P k)) (graphPorts m P k)

variable {m P k j : Nat} {b : Data m P (k+1)}

theorem layered_spec (hn : 3 ≤ k+1) (ha : ok b = true) (hj : j ≤ stages P) :
    let C := layered m P k
    let f := realTape hn b j
    Inputs (dagTrace C (pins b f)) b.env C.size (programD m P k) (variables P (k+1))
      (precision P k) (outlets m P k) (invSystem P k j (assembled b) f) :=
  layer_inputs (graph_spec hn ha hj).2.2

/-- Read actual signed and unsigned bus values. Q is already the complete
    quadratic tensor; the linear part retains exactly the inverse rows. -/
theorem layered_values (hn : 3 ≤ k+1) (ha : ok b = true) (hj : j ≤ stages P)
    {p : Nat} (hp : p < variables P (k+1)) :
    let f := realTape hn b j
    let R := entries P k j (assembled b) f
    let read := observe (layered m P k) (pins b f) (precision P k)
    let out := outlets m P k
    (∀ r, r < variables P (k+1) → read (out.A p r) =
      if isInv (assembled b)[rowIndex P k p]? then R.A p r else MixedCoefficients.fzero) ∧
    (∀ r, r < variables P (k+1) → ∀ l, l < variables P (k+1) → read (out.Q p r l) = R.Q p r l) := by
  have h := layered_spec hn ha hj
  exact ⟨fun r hr => (read_entry (h.A p hp r hr)).2.2, fun r hr l hl =>
    (read_entry (h.Q p hp r hr l hl)).2.2.trans (invSystem_Q p r l)⟩

def Col.InRange (q : Col) (n : Nat) : Prop :=
  match q with
  | .A r => r < n
  | .Q r l => r < n ∧ l < n

theorem layered_column (hn : 3 ≤ k+1) (ha : ok b = true) (hj : j ≤ stages P)
    {t i c : Nat} (ht : t < degree P (k+1)) (hi : i < pad P) (hc : c < k+1)
    (q : Col) (hq : q.InRange (variables P (k+1))) :
    let p := MixedTensor.start (pad P) k t i + c
    observe (layered m P k) (pins b (realTape hn b j)) (precision P k)
      (q.get (outlets m P k) p) = target hn b j t i c q := by
  intro p
  have hp : p < variables P (k+1) := MixedTensor.address_lt hi ht hc
  have h := layered_spec hn ha hj
  rw [← MixedTensor.onFlat_at (fun t i c => target hn b j t i c q) hi hc]
  cases q with
  | A r => exact (read_entry (h.A p hp r hq)).2.2
  | Q r l => exact (read_entry (h.Q p hp r hq.1 l hq.2)).2.2

/-- All gates, even unused ones, have bounded depth. The bound is in the
    length of the original encoding, excluding the extra old tape. -/
theorem layered_budget : ∃ e c, ∀ m P k,
    let L := inputs m P (k+1)
    let C := layered m P k
    C.inputs = arity m P (k+1) ∧ C.size ≤ (L+2)^e ∧
      ∀ i, i < C.size → C.depth i ≤ c * sizeBits L ^ 4 := by
  obtain ⟨e,c,h⟩ := graph_budget
  refine ⟨e+1+e,c,?_⟩
  intro m P k L C
  obtain ⟨hs,hd⟩ := h m P k
  refine ⟨rfl,?_,fun _ hi => Nat.le_trans (bounded_depth (graph m P k) hi) hd⟩
  let D := graph m P k
  change D.size ≤ (L+2)^e at hs
  have ht : BooleanGraph.height D (programD m P k) ≤ D.size := Nat.min_le_right _ _
  have hpos : 0 < (L+2)^e := Nat.pow_pos (by omega)
  have hmul := Nat.mul_le_mul_left ((L+2)^e) (by omega : 2 ≤ L+2)
  change (BooleanGraph.height D (programD m P k)+1)*D.size ≤ _
  rw [Nat.pow_add, Nat.pow_succ]
  exact Nat.mul_le_mul (by omega) hs

#print axioms layer_inputs
#print axioms layered_spec
#print axioms layered_values
#print axioms layered_column
#print axioms layered_budget

end CCV.MixedInvRoute
