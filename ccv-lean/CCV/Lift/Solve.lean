import CCV.Lift.Boolean
import CCV.Lift.Planes
import CCV.Lift.PlaneBound
import CCV.Model.BoolEmbed

namespace CCV.Lift

open CCV.Model

namespace Scalar

/-- The outer option denotes acceptance, the inner one port occupancy.
Only static checks, the count and the exact rational DAG enter this function. -/
def solve (x : Nat → Bool) (gs : List BGate) : Option (Nat → Option Bool) :=
  (check (gs.map (BGate.embed 3))).map fun _ => answer (gs.countP BGate.isCmp) x gs

theorem solve_eq (x : Nat → Bool) (gs : List BGate) :
    solve x gs = (bRun x gs).map Store.out := by
  rw [solve, check_eq_map_run x, run_embed]
  cases h : bRun x gs with
  | none => rfl
  | some s => exact congrArg some (answer_correct h (Nat.le_refl _))

theorem port_gap {x gs s} (h : bRun x gs = some s) {n : Nat}
    (cap : gs.countP BGate.isCmp ≤ n) {p : Nat} {b : Bool} (hp : s.out p = some b) :
    ∃ i X, (net x gs).ports.out p = some i ∧ i < (net x gs).rows.length ∧
      read (alg (PosRat.scale (16 * (n + 1)))) (net x gs).rows i = some X ∧
      (if b then 4 < X.val else X.val < (4 : Rat)⁻¹) :=
  separation h cap (PosRat.fallback_peak n) hp

end Scalar

namespace Mixed

variable {N : Nat} {V : Type} (A : Ops N V) (R : V)

/-- The remaining pointwise norm estimates at the chosen scale, separated
from all assumptions on gates. No history, decoder or DAG occurs here. -/
structure Signal (n : Nat) : Prop where
  zero_add : ∀ a, A.add (A.num 0) a = a
  size : ∀ c, Formed A c → (∀ z ∈ A.slots c, A.le z (coarse A n)) →
    A.le (A.scale (A.inv R) c.C) (A.inv (A.num 65536)) ∧
    A.le (A.scale (A.multiplier R c.tag) c.D) (A.inv (A.num 65536))
  compressions : ∀ u a, A.PD a → A.typed u a →
    A.le (A.compress (A.proj u) (A.inv a)) (A.inv (A.num 65536)) →
    A.le (A.compress (A.compl (A.proj u)) a) (A.inv (A.num 65536)) →
    Close A u (A.bounded a)

def solve [DecidableRel A.le] (x : Nat → Bool) (gs : List (Gate N)) :
    Option (Nat → Option (Val N)) :=
  (check gs).map fun _ => observe A x gs (read (alg A R) (net x gs).rows)

variable {A R}

theorem solve_eq [DecidableRel A.le] (l : Laws A R) (ang : Angles A)
    (x : Nat → Bool) (gs : List (Gate N)) {n : Nat} (cap : gs.length ≤ n)
    (sig : Signal A R n) : solve A R x gs = (run x gs).map Store.out := by
  rw [solve, check_eq_map_run x]
  cases h : run x gs with
  | none => rfl
  | some s =>
    have two : A.le (A.num 0) (A.num 2) := by
      have sm := (l.slots.initial (.bit true)).2
      have ht := sm (Ops.loss true (A.initial (.bit true))) (.head _)
      exact l.trans ht.1.2.1 ht.2
    have peak := coarse_peak l.toOrderLaws sig.zero_add two n
    apply congrArg some
    refine readout l ang h cap _ peak Eq ?_ _ (fun _ a ha => ⟨a, ha, rfl⟩)
    rintro u a c _ pr bounded rfl
    obtain ⟨pos, neg⟩ := sig.size c pr.form bounded
    rw [pr.tag] at neg
    exact sig.compressions u a pr.pd pr.typed (l.trans pr.pos pos) (l.trans pr.neg neg)

end Mixed

#print axioms Scalar.solve_eq
#print axioms Scalar.port_gap
#print axioms Mixed.solve_eq

end CCV.Lift
