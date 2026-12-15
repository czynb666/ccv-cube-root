import CCV.MixedOut.Base
import CCV.MixedSchedule.Terminal

namespace CCV.MixedOut

open MixedSchedule Sharing
open Encoding.Extra.Mixed (Data execute execute_iff execute_linear)
open Model (Val Kind Store)

/-- The panel flag is an alias. A rejected input is distinct from an
    accepted input with an absent port, even if every port is absent. -/
structure Archive (n : Nat) where
  flag : Nat
  row : Nat → Ports n

structure ArchiveWires (v : Trace) (ρ : Env) (z d P : Nat) (ok : Bool)
    {n : Nat} (y : Nat → Option (Val n)) (r : Archive n) : Prop where
  flag : Bit v ρ z d r.flag (.lit ok)
  port : ∀ p, p < 2*P → PortWires v ρ z d (y p) (r.row p)

def Reports (v : Trace) (ρ : Env) (z d : Nat) {m P n : Nat} (b : Data m P n) (r : Archive n) :=
  ∃ y, ArchiveWires v ρ z d P (MixedInput.ok b) y r ∧
    (if MixedInput.ok b then some y else none) = (execute b).map Store.out

variable {m P n a z d p : Nat} {v : Trace} {ρ : Env} {u : Option (Val n)} {w : Ports n}

theorem PortWires.mono {z' d' : Nat} (h : PortWires v ρ z d u w) (hz : z ≤ z') (hd : d ≤ d') :
    PortWires v ρ z' d' u w :=
  ⟨fun k => (h.kind k).mono hz hd, fun x => (h.value x).mono hz hd⟩

theorem PortWires.kind_iff (h : PortWires v ρ z d u w) (k : Option Kind) :
    v.val (w.kind k) = true ↔ u.map Val.kind = k := by
  rw [(h.kind k).eval, Words.Expr.eval, decide_eq_true_eq]

theorem PortWires.value_iff (h : PortWires v ρ z d u w) (x : Option (Val n)) :
    v.val (w.value x) = true ↔ u = x := by
  rw [(h.value x).eval, Words.Expr.eval, decide_eq_true_eq]

theorem PortWires.one_hot (h : PortWires v ρ z d u w) :
    (v.val (w.value u) = true ∧ ∀ x, v.val (w.value x) = true → x = u) ∧
    (v.val (w.kind (u.map Val.kind)) = true ∧ ∀ k, v.val (w.kind k) = true → k = u.map Val.kind) :=
  ⟨⟨(h.value_iff _).mpr rfl, fun _ e => ((h.value_iff _).mp e).symm⟩,
   ⟨(h.kind_iff _).mpr rfl, fun _ e => ((h.kind_iff _).mp e).symm⟩⟩

def atTape (b : Data m P (a+1)) (f : Tape P (a+1)) (p : Nat) :=
  (MixedInput.readKind P (MixedInput.output b) p).map fun k => readout k (Route.cell b f p)

theorem atTape_outside (b : Data m P (a+1)) (f : Tape P (a+1)) (hp : 2*P ≤ p) :
    atTape b f p = none := by
  rw [atTape, MixedInput.readKind, ite_eq_right (Nat.not_lt.mpr hp)]; rfl

theorem atTape_terminal (hn : 3 ≤ a+1) (t : Tick P (a+1)) (b : Data m P (a+1)) :
    atTape b (frame hn t b (stages P)) = terminal hn t b := rfl

/-- Only successful executions need the final tape to agree with the
    numerical trajectory. Safety and one-hot decoding hold on all inputs. -/
theorem atTape_reports {b : Data m P (a+1)} {f : Tape P (a+1)} {r : Archive (a+1)}
    {t : Tick P (a+1)} (hn : 3 ≤ a+1) (ht : CorrectTick hn t)
    (he : MixedInput.ok b = true → f = frame hn t b (stages P))
    (hr : ArchiveWires v ρ z d P (MixedInput.ok b) (atTape b f) r) : Reports v ρ z d b r := by
  refine ⟨_,hr,?_⟩
  cases ha : MixedInput.ok b with
  | false => rw [(MixedInput.flag_reject b).mp ha]; rfl
  | true =>
    obtain ⟨s,hs⟩ := accepted_run ha
    have hex := execute_iff.mpr ⟨_, (MixedInput.accepted ha).1, hn, hs⟩
    rw [he ha, atTape_terminal, terminal_eq hn ht ha hs, hex]; rfl

variable {b : Data m P n} {r : Archive n} {s : Store (Val n)}

theorem Reports.reject (h : Reports v ρ z d b r) : v.val r.flag = false ↔ execute b = none := by
  obtain ⟨_,hr,_⟩ := h
  rw [hr.flag.eval, Words.Expr.eval, MixedInput.flag_reject]

theorem Reports.accepted (h : Reports v ρ z d b r) (hs : execute b = some s) :
    ArchiveWires v ρ z d P true s.out r := by
  obtain ⟨y,hr,he⟩ := h
  have ha : MixedInput.ok b = true := by
    cases h : MixedInput.ok b with
    | true => rfl
    | false => rw [(MixedInput.flag_reject b).mp h] at hs; contradiction
  rw [ha] at hr
  rw [ite_eq_left ha, hs, Option.map_some, Option.some.injEq] at he
  exact he ▸ hr

theorem Reports.value_iff (h : Reports v ρ z d b r) (hp : p < 2*P) (x : Option (Val n)) :
    (v.val r.flag && v.val ((r.row p).value x)) = true ↔
      ∃ s, execute b = some s ∧ s.out p = x := by
  cases hs : execute b with
  | none => simp [h.reject.mpr hs]
  | some s =>
    have ha := h.accepted hs
    simp only [Bool.and_eq_true, ha.flag.eval, Words.Expr.eval, (ha.port p hp).value_iff,
      Option.some.injEq, true_and, exists_eq_left']

theorem Reports.consumed (h : Reports v ρ z d b r) (hs : execute b = some s) (hu : p ∈ s.used) :
    p < 2*P ∧ ∃ x, s.out p = some x ∧ PortWires v ρ z d (some x) (r.row p) := by
  obtain ⟨_,_,_,hr⟩ := execute_iff.mp hs
  obtain ⟨x,hx⟩ := (Model.run_linear hr).2.2.2.usedOut p hu
  have hp := (execute_linear hs).2.2 p x hx
  exact ⟨hp,x,hx,hx ▸ (h.accepted hs).port p hp⟩

/-- Both positions for a padding record remain observable as `none`, no
    matter what comes after that record. -/
theorem Reports.padding (h : Reports v ρ z d b r) (hs : execute b = some s) (i : Fin P)
    (hi : MixedInput.records b i = .pad) :
    PortWires v ρ z d none (r.row (2*i.val)) ∧ PortWires v ρ z d none (r.row (2*i.val+1)) := by
  obtain ⟨ds,hds,_,hr⟩ := execute_iff.mp hs
  rw [MixedInput.records_eq hds] at hi
  let gs := List.ofFn ds
  have he : gs = gs.take i.val ++ ds i :: gs.drop (i.val+1) := by
    have e := List.take_append_drop (i.val+1) gs
    simp [gs, List.take_add_one] at e
    exact e.symm
  change Model.run b.input gs = some s at hr
  rw [he] at hr
  have hh := (Model.run_equation hr).2
  have hl : (gs.take i.val).length = i.val := by simp [gs, Nat.le_of_lt i.isLt]
  simp only [hi, Model.Gate.eval, hl, Option.some.injEq, Prod.mk.injEq] at hh
  have ha := h.accepted hs
  constructor
  · rw [hh.1]; exact ha.port _ (by omega)
  · rw [hh.2]; exact ha.port _ (by omega)

#print axioms PortWires.one_hot
#print axioms atTape_terminal
#print axioms atTape_reports
#print axioms Reports.reject
#print axioms Reports.value_iff
#print axioms Reports.consumed
#print axioms Reports.padding

end CCV.MixedOut
