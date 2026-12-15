import CCV.MixedSchedule.Loop

namespace CCV.MixedSchedule.Loop

open Sharing Words
open Encoding.Extra.Mixed (Data execute)
open MixedInput (inputs ok)
open Route (PanelWires TapeWires Routed)

variable {m P a p z d : Nat} (hn : 3 ≤ a+1) (q : Pass)
    {b : Data m P (a+1)} {v : Trace}

abbrev Ports := RowLayout.Grid × Route.Outlets

def body (m P : Nat) : Build Ports :=
  seqB (MixedInput.frontB m P (a+1) id) fun y =>
  seqB (roundsB hn q m P y (stages P)) fun u =>
  seqB (Route.allB P (a+1) y u) fun r => pureB (y,r)

def cost (m P N : Nat) := MixedInput.cost m P N +
  (size q m P N (stages P) + Route.total P N)

def latency (m P N : Nat) := MixedInput.latency m P N + delay q m P N (stages P) + Route.height P + 1

structure Connected (v : Trace) (z d : Nat) (b : Data m P (a+1)) (r : Ports) : Prop where
  panel : PanelWires v b.env z d b r.1
  data : ∃ f, Routed v b.env z d b f r.2 ∧
    (ok b = true → f = frame hn (defaultTick P (a+1)) b (stages P))

theorem body_spec (hq : Implements hn q m P) (d : Nat)
    (hx : Rep v b.env (inputs m P (a+1)) 0 (inputs m P (a+1)) id Expr.var)
    (hz : inputs m P (a+1) ≤ z) :
    Spec v z (body hn q m P) (cost q m P (a+1))
      (Connected hn v (z+cost q m P (a+1)) (d+latency q m P (a+1)) b) := by
  rw [body, cost, latency, ← Nat.add_assoc z, ← Nat.add_assoc (z+MixedInput.cost m P (a+1)),
    ← Nat.add_assoc d, ← Nat.add_assoc d, ← Nat.add_assoc d]
  refine Spec.seq (MixedInput.front_spec (b := b) (hx.mono hz (Nat.zero_le d))) ?_
  intro y hy
  have hp : PanelWires v b.env (z+MixedInput.cost m P (a+1)) (d+MixedInput.latency m P (a+1)) b y := hy
  refine Spec.seq (rounds_spec hn q hq (Nat.le_refl _) hx (Nat.le_trans hz (Nat.le_add_right _ _)) hp) ?_
  rintro u ⟨f,hf,he⟩
  refine Spec.seq (m := 0) (Route.all_spec (hp.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hf) ?_
  intro r hr
  exact Spec.pure ⟨hp.mono (by omega) (by omega), f, hr, he⟩

def graph (m P : Nat) := fromInputs (inputs m P (a+1)) (body hn q m P)
def ports (m P : Nat) := (body hn q m P (inputs m P (a+1))).out

theorem graph_spec (hq : Implements hn q m P) (b : Data m P (a+1)) :
    let D := graph hn q m P
    D.size = inputs m P (a+1) + cost q m P (a+1) ∧
    Safe (inputs m P (a+1)) (body hn q m P (inputs m P (a+1))) ∧
    Connected hn (dagTrace D (List.ofFn b.bits)) D.size (latency q m P (a+1)) b (ports hn q m P) := by
  have hx := inputs_rep (inputs m P (a+1)) (body hn q m P) (List.ofFn b.bits)
  rw [MixedInput.input_eq] at hx
  have h := body_spec hn q (b := b) hq 0 hx (Nat.le_refl _)
  rw [Nat.zero_add] at h
  obtain ⟨sz,hs,_,hc⟩ := compile_spec (d := inputsDag (inputs m P (a+1)))
    (p := body hn q m P) (x := List.ofFn b.bits) h
  change (graph hn q m P).size = inputs m P (a+1) + cost q m P (a+1) at sz
  refine ⟨sz, hs, ?_⟩
  rw [← sz] at hc
  exact hc

/-- The returned bit is a Boolean expression over actual earlier gate
    numbers. Its formula depth is separate from the DAG's allocation. -/
def line (m P p : Nat) (u : Model.Val (a+1)) :=
  Route.line P (ports hn q m P).1 (ports hn q m P).2 p u

theorem line_spec (hq : Implements hn q m P) (b : Data m P (a+1))
    (hp : p < 2*P) (u : Model.Val (a+1)) :
    (line hn q m P p u).eval ((graph hn q m P).eval (List.ofFn b.bits)) = true ↔
      ∃ s, execute b = some s ∧ s.out p = some u := by
  have h := (graph_spec hn q hq b).2.2
  obtain ⟨f,hf,he⟩ := h.data
  refine (Route.line_eval h.panel hf hp u).trans ?_
  cases ha : ok b with
  | false => simp [(MixedInput.flag_reject b).mp ha]
  | true =>
    obtain ⟨s,hs⟩ := accepted_run ha
    have hex : execute b = some s := Encoding.Extra.Mixed.execute_iff.mpr
      ⟨MixedInput.records b, (MixedInput.accepted ha).1, hn, hs⟩
    rw [he ha, and_iff_right rfl]
    change terminal hn (defaultTick P (a+1)) b p = some u ↔ _
    rw [terminal_eq hn (tick_ok hn P) ha hs, hex]
    simp

def read (m P p : Nat) (xs : List Bool) (u : Model.Val (a+1)) : Bool :=
  if xs.length = inputs m P (a+1) ∧ p < 2*P then
    (line hn q m P p u).eval ((graph hn q m P).eval xs)
  else false

theorem read_iff (hq : Implements hn q m P) (xs : List Bool) (p : Nat) (u : Model.Val (a+1)) :
    read hn q m P p xs u = true ↔
      ∃ b : Data m P (a+1), ∃ ds s, xs = List.ofFn b.bits ∧ Encoding.Extra.Mixed.Reads b ds ∧
        Model.run b.input (List.ofFn ds) = some s ∧ s.out p = some u := by
  rw [read]
  constructor
  · intro h
    split at h
    next hgood =>
      let b : Data m P (a+1) := ⟨fun i => xs[i.val]'(hgood.1.symm ▸ i.isLt)⟩
      have he : xs = List.ofFn b.bits := by
        apply List.ext_getElem
        · exact hgood.1.trans List.length_ofFn.symm
        intro i hi hj
        rw [List.getElem_ofFn]
      rw [he] at h
      obtain ⟨s,hs,hout⟩ := (line_spec hn q hq b hgood.2 u).mp h
      obtain ⟨ds,hr,_,hrun⟩ := Encoding.Extra.Mixed.execute_iff.mp hs
      exact ⟨b,ds,s,he,hr,hrun,hout⟩
    next => contradiction
  · rintro ⟨b,ds,s,rfl,hr,hs,ho⟩
    obtain ⟨ht,_,_,hb⟩ := Model.run_linear hs
    rw [List.length_ofFn] at ht
    have hp : p < 2*P := ht ▸ hb.bound p u ho
    rw [ite_eq_left ⟨List.length_ofFn,hp⟩]
    exact (line_spec hn q hq b hp u).mpr ⟨s,Encoding.Extra.Mixed.execute_iff.mpr ⟨ds,hr,hn,hs⟩,ho⟩

#print axioms body_spec
#print axioms graph_spec
#print axioms line_spec
#print axioms read_iff

end CCV.MixedSchedule.Loop
