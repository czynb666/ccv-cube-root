import CCV.MixedOut.Archive

namespace CCV.MixedOut

open MixedSchedule Sharing
open Model (Val Store)
open Encoding.Extra.Mixed (Data execute execute_linear)

variable {m P n a z d : Nat} {v : Trace} {ρ : Env} {u : Option (Val n)} {w : Ports n}
    {r : Archive n} {b : Data m P n}

/-- External interpretation of already produced, simultaneous one-hot bits.
    The search here is not part of the gate builder. -/
def labels (n : Nat) : List (Option (Val n)) :=
  [none, some (.bit false), some (.bit true), some (.plane .bot), some (.plane .top)] ++
    (List.finRange n).map (fun i => some (.plane (.atom i)))

private theorem mem_labels (x : Option (Val n)) : x ∈ labels n := by
  rcases x with _ | ((_ | _) | (_ | i | _)) <;> simp [labels]

def Ports.read (w : Ports n) (σ : Env) : Option (Val n) :=
  ((labels n).find? fun x => σ (w.value x)).join

def Archive.read (r : Archive n) (P : Nat) (σ : Env) : Nat → Option (Val n) := fun p =>
  if p < 2*P then (r.row p).read σ else none

def Archive.result (r : Archive n) (P : Nat) (σ : Env) :=
  if σ r.flag then some (r.read P σ) else none

theorem PortWires.read (h : PortWires v ρ z d u w) : w.read v.val = u := by
  unfold Ports.read
  cases he : (labels n).find? (fun x => v.val (w.value x)) with
  | none => exact False.elim (List.find?_eq_none.mp he _ (mem_labels u) h.one_hot.1.1)
  | some x =>
    have hx := List.find?_some he
    exact ((h.value_iff x).mp hx).symm

theorem ArchiveWires.read {ok : Bool} {y : Nat → Option (Val n)}
    (h : ArchiveWires v ρ z d P ok y r) (ho : ∀ p, 2*P ≤ p → y p = none) :
    r.read P v.val = y := by
  funext p
  rw [Archive.read]
  split
  next hp => exact (h.port p hp).read
  next hp => exact (ho p (Nat.le_of_not_lt hp)).symm

theorem ArchiveWires.terminal {b : Data m P (a+1)} {r : Archive (a+1)}
    {t : Tick P (a+1)} {hn : 3 ≤ a+1}
    (h : ArchiveWires v ρ z d P (MixedInput.ok b) (MixedSchedule.terminal hn t b) r) :
    r.read P v.val = MixedSchedule.terminal hn t b :=
  h.read fun _ hp => atTape_outside b (frame hn t b (stages P)) hp

theorem Reports.read (h : Reports v ρ z d b r) : r.result P v.val = (execute b).map Store.out := by
  rw [Archive.result]
  cases hs : execute b with
  | none => rw [h.reject.mpr hs]; rfl
  | some s =>
    have ha := h.accepted hs
    have ho : ∀ p, 2*P ≤ p → s.out p = none := by
      intro p hp
      cases hv : s.out p with
      | none => rfl
      | some x => exact False.elim (Nat.not_lt_of_ge hp ((execute_linear hs).2.2 p x hv))
    rw [ha.flag.eval, ha.read ho]; rfl

#print axioms PortWires.read
#print axioms ArchiveWires.terminal
#print axioms Reports.read

end CCV.MixedOut
