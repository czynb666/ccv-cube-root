import CCV.MixedHistory.Supply
import CCV.MixedHistory.Bounds
import CCV.HistoryVerifier.Scaling

namespace CCV.MixedHistory
open Replay HistoryVerifier
open FullGraph (Budget Depth)

variable {M : Machine} {g : Gen} {x : List Bool} {e c d k T p U m P R a : Nat}

/-- No witness, gate number, schedule or legal execution is an argument
    of the solver. The implementation proof discharges termination. -/
def solve (hn : 3 ≤ k+1) (hb : Budget e c) (hd : Depth c d)
    (g : Gen) (x : List Bool) (p U m P : Nat) (t : Fin (T+1)) (q : Bit M T) : Option Bool :=
  (simulation e d M g x T p U m P k).solve (implements hn hb hd m P) t q

theorem solve_spec (hn : 3 ≤ k+1) (hb : Budget e c) (hd : Depth c d)
    (g : Gen) (x : List Bool) (p U m P : Nat) (t : Fin (T+1)) (q : Bit M T) :
    (supply M g x T p U m P (k+1) ↔ solve hn hb hd g x p U m P t q = some (truth x t q)) ∧
    (¬ supply M g x T p U m P (k+1) ↔ solve hn hb hd g x p U m P t q = none) := by
  have h := Instance.solve_spec (e := simulation e d M g x T p U m P k) (implements hn hb hd m P) t q
  exact ⟨supply_iff.trans h.2.1, (not_congr supply_iff).trans h.2.2⟩

def workFactor (e d R a k : Nat) :=
  multiplier (costFactor R a k (registerFactor e d) d) 1 2 4

def coefficient (M : Machine) (g : Gen) (e d R a k : Nat) :=
  Instance.factor M g (shapeFactor R a k * 2) (workFactor e d R a k)

/-- Use the scale `T+1` for the record count, including a constant
    number of records at clock zero. Return both charges to scale `T`. -/
theorem limits (hp : P ≤ R*(T+1)) (hm : m ≤ (T+2)^a) :
    (simulation e d M g x T p U m P k).Shape (shapeFactor R a k * 2) ∧
    work e d m P k ≤ workFactor e d R a k * (Capacity.blocks T * sizeBits T ^ 4) := by
  have hm' : m ≤ (T+1+2)^a := Nat.le_trans hm (Nat.pow_le_pow_left (by omega) a)
  have hlog : sizeBits (T+1) ≤ 2*sizeBits T := by
    have h := log_add T 1
    have h₁ : sizeBits 1 = 2 := by decide
    have h₂ : 2 ≤ sizeBits T := log_mono (Nat.zero_le T)
    omega
  constructor
  · refine Nat.le_trans (shape_le (k := k) hp hm') ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hlog
  · refine Nat.le_trans (work_le e d m P k) (Nat.le_trans (cost_le hp hm') ?_)
    exact scale_work (show T+1 ≤ 1*(T+1) by simp) hlog _ 4

theorem history (hn : 3 ≤ k+1) (hb : Budget e c) (hd : Depth c d)
    (hx : x.length ≤ T) (hp : P ≤ R*(T+1)) (hm : m ≤ (T+2)^a)
    (ok : supply M g x T p U m P (k+1)) (t : Fin (T+1)) (q : Bit M T) :
    solve hn hb hd g x p U m P t q = some (truth x t q) ∧
      (simulation e d M g x T p U m P k).Measured t q (coefficient M g e d R a k * order T p U 4) := by
  obtain ⟨hs,hw⟩ := limits (e := e) (d := d) (k := k) (M := M) (g := g) (x := x)
    (p := p) (U := U) hp hm
  exact Instance.history_of_device (e := simulation e d M g x T p U m P k)
    (implements hn hb hd m P) hx hs (by decide : 1 ≤ 4) hw (supply_iff.mp ok) t q

/-- The very same space bound holds when no candidate is good, including
    the case of a supplier that never returns a bit. -/
theorem bounded_run (hn : 3 ≤ k+1) (hb : Budget e c) (hd : Depth c d)
    (g : Gen) (p U : Nat) (hx : x.length ≤ T) (hp : P ≤ R*(T+1)) (hm : m ≤ (T+2)^a)
    (t : Fin (T+1)) (q : Bit M T) :
    let V := (simulation e d M g x T p U m P k).search t q
    let B := coefficient M g e d R a k * order T p U 4
    ∃ n z, Run.iter V.step V.start n = some z ∧ V.step z = none ∧
      V.read z = some (solve hn hb hd g x p U m P t q) ∧
      Run.peak V.step V.cost V.start n ≤ B ∧ V.workspace n ≤ B := by
  let E := simulation e d M g x T p U m P k
  obtain ⟨hs,hw⟩ := limits (e := e) (d := d) (k := k) (M := M) (g := g) (x := x)
    (p := p) (U := U) hp hm
  have bound := Instance.estimate (e := E) hx hs (by decide : 1 ≤ 4) hw
  have hr := (Instance.solve_spec (e := E) (implements hn hb hd m P) t q).1
  exact hr.physical bound (Nat.lt_of_lt_of_le (Nat.succ_pos _) (log_order T p U (by decide : 1 ≤ 4)))

#print axioms solve
#print axioms solve_spec
#print axioms limits
#print axioms history
#print axioms bounded_run

end CCV.MixedHistory
