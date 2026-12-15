import CCV.Model.Core
import CCV.Model.Linear

namespace CCV.Model

variable {N : Nat}

theorem BGate.locality (x : Nat → Bool) (g : BGate) (v w : Nat → Option Bool)
    (h : ∀ p ∈ g.refs, v p = w p) : g.eval x v = g.eval x w := by
  cases g <;> simp [refs] at h <;> simp [eval, h]

theorem Gate.locality (x : Nat → Bool) (g : Gate N) (v w : Nat → Option (Val N))
    (h : ∀ p ∈ g.refs, v p = w p) : g.eval x v = g.eval x w := by
  cases g <;> simp [refs] at h <;> simp [eval, h]

theorem BGate.reads (x : Nat → Bool) (g : BGate) (v : Nat → Option Bool) (z)
    (h : g.eval x v = some z) (p : Nat) (hp : p ∈ g.refs) : ∃ a, v p = some a := by
  cases hv : v p with
  | some a => exact ⟨a, rfl⟩
  | none =>
    cases g <;> simp [refs] at hp
    all_goals first | subst p | rcases hp with rfl | rfl
    all_goals simp [eval, hv] at h
    all_goals split at h <;> simp_all

theorem Gate.reads (x : Nat → Bool) (g : Gate N) (v : Nat → Option (Val N)) (z)
    (h : g.eval x v = some z) (p : Nat) (hp : p ∈ g.refs) : ∃ a, v p = some a := by
  cases hv : v p with
  | some a => exact ⟨a, rfl⟩
  | none =>
    cases g <;> simp [refs] at hp
    all_goals first | subst p | rcases hp with rfl | rfl
    all_goals simp [eval, hv] at h
    all_goals repeat' split at h
    all_goals simp_all

def boolean (x : Nat → Bool) : Kernel BGate Bool :=
  ⟨BGate.refs, fun g => g.eval x, BGate.reads x, BGate.locality x⟩

def mixed (N : Nat) (x : Nat → Bool) : Kernel (Gate N) (Val N) :=
  ⟨Gate.refs, fun g => g.eval x, Gate.reads x, Gate.locality x⟩

theorem bRun_iff_trace {x gs s} : bRun x gs = some s ↔ (boolean x).Trace gs s :=
  Kernel.exec_iff_trace (K := boolean x)

theorem run_iff_trace {x} {gs : List (Gate N)} {s} :
    run x gs = some s ↔ (mixed N x).Trace gs s :=
  Kernel.exec_iff_trace (K := mixed N x)

theorem bRun_linear {x gs s} (h : bRun x gs = some s) :
    s.time = gs.length ∧ s.used = gs.flatMap BGate.refs ∧
    (gs.flatMap BGate.refs).Nodup ∧ s.Valid := by
  have t := bRun_iff_trace.mp h
  exact ⟨t.time, t.used, t.linear, t.valid⟩

theorem run_linear {x} {gs : List (Gate N)} {s} (h : run x gs = some s) :
    s.time = gs.length ∧ s.used = gs.flatMap Gate.refs ∧
    (gs.flatMap Gate.refs).Nodup ∧ s.Valid := by
  have t := run_iff_trace.mp h
  exact ⟨t.time, t.used, t.linear, t.valid⟩

theorem bRun_equation {x gs hs g s} (h : bRun x (gs ++ g :: hs) = some s) :
    (∀ p ∈ g.refs, p < 2 * gs.length) ∧
    g.eval x s.out = some (s.out (2 * gs.length), s.out (2 * gs.length + 1)) :=
  (bRun_iff_trace.mp h).equation

theorem run_equation {x} {gs hs : List (Gate N)} {g s} (h : run x (gs ++ g :: hs) = some s) :
    (∀ p ∈ g.refs, p < 2 * gs.length) ∧
    g.eval x s.out = some (s.out (2 * gs.length), s.out (2 * gs.length + 1)) :=
  (run_iff_trace.mp h).equation

#print axioms bRun_iff_trace
#print axioms run_iff_trace
#print axioms bRun_linear
#print axioms run_linear
#print axioms bRun_equation
#print axioms run_equation

end CCV.Model
