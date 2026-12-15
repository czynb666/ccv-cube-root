import CCV.HistoryVerifier.Virtual
import CCV.LayerCursor.Readout
import CCV.LayerCursor.Address

namespace CCV.HistoryVerifier
open Replay Generator IndexExpr LayerCursor

abbrev Archive := Nat → Option Bool
abbrev Semantics := List Bool → Archive → Prop

/-- A mixed physical slot has a Boolean lane, then one indicator lane
    each for bottom, top, and the `N` atoms. Presence checks the type. -/
inductive Layout where
  | binary
  | mixed (N : Nat)

def Layout.code : Layout → Port → Nat
  | .binary, q => Address.request q
  | .mixed _, .flag => 0
  | .mixed N, .present i => i/(N+3)*(N+7) + (if i%(N+3) = 0 then 1 else 2) + 1
  | .mixed N, .value i => i/(N+3)*(N+7) + (4 + i%(N+3)) + 1

/-- The address and evaluator programs, physical shape, and request width.
    These parameters are independent of all supplied description bits. -/
structure Device where
  f : Gen
  g : Gen
  params : List Bool
  W : Nat
  n : Nat
  L : Nat
  layout : Layout

namespace Device

def request (d : Device) (q : Port) := word d.W (d.layout.code q)

/-- The only network interface. It is about the original Boot machine
    on arbitrary tapes. It mentions neither histories nor suppliers. -/
def Implements (d : Device) (legal : Semantics) (w : Nat) : Prop :=
  ∀ xs : List Bool, xs.length = d.L → ∃ reply : Port → Bool,
    (∀ q, q.Valid d.n → ∃ root,
      Run (Boot.next d.params xs) Boot.live w (Boot.start d.f d.g d.params (d.request q))
        (.eval (final d.g root (reply q)))) ∧
    ∀ out, legal xs out ↔ reply .flag = true ∧ Readout.ports d.n reply = out

def ask (d : Device) (get : Fin d.L → Prog Bool) (q : Port) : Prog Bool :=
  Virtual.program d.f d.g d.params (d.request q) get

def port (d : Device) (get : Fin d.L → Prog Bool) (j : Nat) : Prog (Option Bool) :=
  if j < 2*d.n then
    (d.ask get (.present j)).bind fun ok =>
    (d.ask get (.value j)).bind fun b =>
    .ret (if ok then some b else none)
  else .ret none

def space (d : Device) (B w : Nat) := Virtual.cost d.params.length d.L B w + 4

theorem reads {d : Device} {legal : Semantics} {w B : Nat} (hd : d.Implements legal w)
    {get : Fin d.L → Prog Bool} {xs : List Bool} (hx : xs.length = d.L)
    (hg : ∀ i : Fin d.L, (get i).Runs B (xs[i.val]?.getD false)) :
    ∃ flag out, (d.ask get .flag).Runs (d.space B w) flag ∧
      (∀ j, (d.port get j).Runs (d.space B w) (out j)) ∧
      ∀ y, legal xs y ↔ flag = true ∧ out = y := by
  obtain ⟨r, hr, he⟩ := hd xs hx
  let C := Virtual.cost d.params.length d.L B w
  have query (q : Port) (hq : q.Valid d.n) : (d.ask get q).Runs C (r q) := by
    obtain ⟨_, h⟩ := hr q hq
    exact Virtual.run hx hg h
  refine ⟨r .flag, Readout.ports d.n r, (query .flag trivial).mono (Nat.le_add_right ..), ?_, he⟩
  intro j
  rw [port, Readout.ports]
  split
  next hj =>
    simp only [hj, true_and]
    refine Prog.Runs.mono (b := max C (1 + max C (1+2))) ?_ ?_
    · refine Prog.Runs.bind (c := max C (1+2)) (query (.present j) hj) ?_
      refine Prog.Runs.bind (c := 2) (query (.value j) hj) ?_
      exact Prog.ret_run _
    change max C (1 + max C (1+2)) ≤ C+4
    omega
  next hj =>
    simp only [hj, false_and, ite_false]
    exact (Prog.ret_run _).mono (Nat.le_trans (by decide : width (Option Bool) ≤ 4)
      (Nat.le_add_left ..))

#print axioms reads

end Device
end CCV.HistoryVerifier
