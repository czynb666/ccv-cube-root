import CCV.HistoryVerifier.Device
import CCV.FullGraph.Bounds

namespace CCV.HistoryVerifier.Mixed
open Replay Model IndexExpr LayerCursor
open MixedRoots (Root)
open Encoding.Extra.Mixed (Data execute)

variable {m P N : Nat}

def laneKind (k : Nat) := if k = 0 then Kind.bit else Kind.plane

def lane (N : Nat) (k : Nat) : Val N :=
  if k = 0 then .bit true else if k = 1 then .plane .bot else if k = 2 then .plane .top
  else if h : k-3 < N then .plane (.atom ⟨_, h⟩) else .plane .bot

def route (P N : Nat) : Port → Root P N
  | .flag => .flag
  | .present i => if h : i/(N+3) < 2*P then .kind ⟨_, h⟩ (some (laneKind (i%(N+3)))) else .flag
  | .value i => if h : i/(N+3) < 2*P then .value ⟨_, h⟩ (some (lane N (i%(N+3)))) else .flag

theorem slot {i : Nat} (h : i < 2*(P*(N+3))) : i/(N+3) < 2*P := by
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < N+3), Nat.mul_assoc]; exact h

private theorem laneCol {k : Nat} (h : k < N+3) :
    MixedRoots.Out.valueCol (some (lane N k)) = 4+k := by
  unfold lane
  split
  · subst k; rfl
  split
  · subst k; rfl
  split
  · subst k; rfl
  rw [dite_eq_left (by omega)]
  change k-3+7 = _; omega

theorem route_eq {q : Port} (h : q.Valid (P*(N+3))) :
    (Layout.mixed N).code q = FullGraph.Packet.request (route P N q) := by
  cases q with
  | flag => rfl
  | present i =>
    rw [route, dite_eq_left (slot h), FullGraph.Packet.request, Layout.code, laneKind]
    split <;> rfl
  | value i =>
    rw [route, dite_eq_left (slot h), FullGraph.Packet.request, Layout.code,
      laneCol (Nat.mod_lt _ (by omega))]

/-- Canonical binary projections of the typed archive. A wrong-kind or
    absent slot cannot supply a bit. -/
def archive (P : Nat) (s : Store (Val N)) : Archive := fun i =>
  let a := s.out (i/(N+3))
  if i < 2*(P*(N+3)) ∧ a.map Val.kind = some (laneKind (i%(N+3))) then
    some (decide (a = some (lane N (i%(N+3))))) else none

theorem ports_eq {s : Store (Val N)} {r : Root P N → Bool}
    (hr : ∀ q, r q = true ↔ q.Matches s) :
    Readout.ports (P*(N+3)) (fun q => r (route P N q)) = archive P s := by
  funext i
  by_cases hi : i < 2*(P*(N+3))
  · have h := slot hi
    have hv := hr (.value ⟨_, h⟩ (some (lane N (i%(N+3)))))
    have hk := hr (.kind ⟨_, h⟩ (some (laneKind (i%(N+3)))))
    have eq : r (.value ⟨_, h⟩ (some (lane N (i%(N+3))))) =
        decide (s.out (i/(N+3)) = some (lane N (i%(N+3)))) := by
      apply Bool.eq_iff_iff.mpr
      rw [hv]; simp [Root.Matches]
    simp only [Readout.ports, archive, route, dite_eq_left h, hk, eq, Root.Matches]
  · simp [Readout.ports, archive, hi]

def input (m P N : Nat) (xs : List Bool) : Data m P N := ⟨fun i => xs[i.val]?.getD false⟩

theorem input_eq {xs : List Bool} (hx : xs.length = MixedInput.inputs m P N) :
    List.ofFn (input m P N xs).bits = xs := by
  apply List.ext_getElem (by rw [List.length_ofFn, hx]; rfl)
  intro i _ hi
  rw [List.getElem_ofFn]
  simp [input, List.getElem?_eq_getElem hi]

def legal (m P N : Nat) (xs : List Bool) (out : Archive) : Prop :=
  ∃ s, execute (input m P N xs) = some s ∧ archive P s = out

theorem legal_iff {xs : List Bool} {r : Root P N → Bool}
    (h : ∀ q, (r .flag && r q) = true ↔
      ∃ s, execute (input m P N xs) = some s ∧ q.Matches s) (a : Archive) :
    legal m P N xs a ↔ r .flag = true ∧ Readout.ports (P*(N+3)) (fun q => r (route P N q)) = a := by
  have hp := h .flag
  unfold legal
  cases he : execute (input m P N xs) with
  | none =>
    have z : r .flag ≠ true := by intro t; have := hp.mp (by simp [t]); simp [he] at this
    simp [z]
  | some s =>
    have t : r .flag = true := by simpa using hp.mpr ⟨s, he, trivial⟩
    have hr : ∀ q, r q = true ↔ q.Matches s := by
      intro q; simpa [he, t] using h q
    rw [ports_eq hr]
    simp [t]

#print axioms route_eq
#print axioms ports_eq
#print axioms legal_iff

end CCV.HistoryVerifier.Mixed
