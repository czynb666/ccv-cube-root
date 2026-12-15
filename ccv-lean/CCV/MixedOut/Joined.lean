import CCV.MixedOut.Checked
import CCV.MixedOut.Read
import CCV.MixedSchedule.Resources

namespace CCV.MixedOut.Joined

open MixedSchedule Sharing
open MixedInput (inputs)
open Encoding.Extra.Mixed (Data)

variable {m P a z d : Nat} {v : Trace} {b : Data m P (a+1)} {r : Loop.Ports}
    (hn : 3 ≤ a+1) (q : Loop.Pass)

/-- `Loop.body` already contains the selector for each coordinate bit. -/
def finishB (P a : Nat) (r : Loop.Ports) := seqB (tailB P a r.1 r.2) (maskB P)
def extra (P n : Nat) := tailN P n + maskN P n

theorem finish_spec (hr : Loop.Connected hn v z d b r) :
    Spec v z (finishB P a r) (extra P (a+1))
      (OutputWires v b.env (z+extra P (a+1)) (d+tailD P (a+1)+1) b) := by
  obtain ⟨f,hf,he⟩ := hr.data
  rw [finishB, extra, ← Nat.add_assoc z]
  refine Spec.seq (tail_spec hr.panel hf) ?_
  intro y hy
  exact mask_spec (atTape_reports hn (Loop.tick_ok hn P) he hy)

private def noRows (n i : Nat) : Output n :=
  ⟨⟨i,fun _ => ⟨fun _ => i,fun _ => i⟩⟩,fun _ _ => i⟩

def body (m P : Nat) : Build (Output (a+1)) :=
  if P = 0 then
    seqB (MixedInput.frontB m P (a+1) id) fun y => pureB (noRows (a+1) (y (4*P+2) 0))
  else seqB (Loop.body hn q m P) (finishB P a)

def charge (m P n : Nat) :=
  if P = 0 then MixedInput.cost m P n else Loop.cost q m P n + extra P n

def delay (m P n : Nat) :=
  if P = 0 then MixedInput.latency m P n else Loop.latency q m P n + tailD P n + 1

private theorem empty_wires (hn : 3 ≤ a+1) {b : Data m 0 (a+1)} {panel : RowLayout.Grid}
    (hy : Route.PanelWires v b.env z d b panel) :
    OutputWires v b.env z d b (noRows (a+1) (panel 2 0)) := by
  refine ⟨?_,fun _ hp => False.elim (Nat.not_lt_zero _ hp)⟩
  refine atTape_reports hn (Loop.tick_ok hn 0) (f := frame hn (defaultTick 0 (a+1)) b (stages 0))
    (fun _ => rfl) ?_
  exact ⟨hy 2 (by decide) 0 (by decide),fun _ hp => False.elim (Nat.not_lt_zero _ hp)⟩

theorem body_spec (hq : P ≠ 0 → Loop.Implements hn q m P)
    (hx : Rep v b.env (inputs m P (a+1)) 0 (inputs m P (a+1)) id Words.Expr.var) :
    Spec v (inputs m P (a+1)) (body hn q m P) (charge q m P (a+1))
      (OutputWires v b.env (inputs m P (a+1)+charge q m P (a+1)) (delay q m P (a+1)) b) := by
  rw [body, charge, delay]
  split
  next hp =>
    subst P
    have hf := MixedInput.front_spec (b := b) hx
    rw [Nat.zero_add] at hf
    exact Spec.seq (m := 0) hf fun _ hy => Spec.pure (empty_wires hn hy)
  next hp =>
    have hh := Loop.body_spec hn q (hq hp) 0 (b := b) hx (Nat.le_refl _)
    rw [Nat.zero_add] at hh
    rw [← Nat.add_assoc (inputs m P (a+1))]
    exact Spec.seq hh fun _ => finish_spec hn

def graph (m P : Nat) := fromInputs (inputs m P (a+1)) (body hn q m P)
def ports (m P : Nat) := (body hn q m P (inputs m P (a+1))).out

theorem graph_spec (hq : P ≠ 0 → Loop.Implements hn q m P) (b : Data m P (a+1)) :
    let C := graph hn q m P
    let L := inputs m P (a+1)
    C.size = L+charge q m P (a+1) ∧ Safe L (body hn q m P L) ∧
      (∀ i, i < charge q m P (a+1) → C.gate (L+i) = (body hn q m P L).gate i) ∧
      OutputWires (dagTrace C (List.ofFn b.bits)) b.env C.size (delay q m P (a+1)) b
        (ports hn q m P) := by
  intro C L
  have hx := inputs_rep L (body hn q m P) (List.ofFn b.bits)
  rw [MixedInput.input_eq] at hx
  obtain ⟨hs,hw,he,hr⟩ := compile_spec (d := inputsDag L) (p := body hn q m P) (x := List.ofFn b.bits)
    (body_spec hn q hq (b := b) hx)
  change C.size = L+charge q m P (a+1) at hs
  refine ⟨hs,hw,he,?_⟩
  rw [hs]; exact hr

#print axioms finish_spec
#print axioms body_spec
#print axioms graph_spec

end CCV.MixedOut.Joined
