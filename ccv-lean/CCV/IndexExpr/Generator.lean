import CCV.IndexExpr.Gate
import CCV.Registers.Peak
import CCV.Registers.Start

namespace CCV.IndexExpr
open Registers Replay Generator

def arg (i : Nat) : Bank 1 := fun _ => i

namespace GateExpr

def regs (g : GateExpr 1) : Nat := 1 + g.extra + 1
def src (g : GateExpr 1) : Fin g.regs := ⟨0, Nat.succ_pos _⟩
def dst (g : GateExpr 1) : Fin g.regs := ⟨1, by unfold regs; omega⟩
def query (g : GateExpr 1) : Query g.regs := g.code (fun _ => g.src) g.dst
def gen (g : GateExpr 1) : Gen := g.query.gen g.src

/-- `r` bounds the external ID. `exponent` also covers the parameter and
    all local arithmetic, independently of which branch will run. -/
def exponent (g : GateExpr 1) (r : Nat) := max 1 (max r (g.degree r))
def width (g : GateExpr 1) (r n : Nat) := g.exponent r * sizeBits n
def budget (g : GateExpr 1) (r n : Nat) := (g.regs * g.exponent r + 1) * sizeBits n

variable {k r n i : Nat}

theorem placed (g : GateExpr 1) (i : Nat) :
    Placed (fun _ => g.src) (arg i) (start g.src i) g.dst :=
  fun _ => ⟨show 0 < 1 from Nat.zero_lt_one, put_at ..⟩

theorem enough (g : GateExpr 1) : g.dst.val + g.extra < g.regs := Nat.lt_succ_self _

theorem at_id (g : GateExpr 1) (r : Nat) (h : g.exponent r ≤ k) (hi : i < (n+2)^r) :
    Yields n (k * sizeBits n) g.query (start g.src i) (g.eval n (arg i)) := by
  unfold exponent at h
  exact g.yields r (by omega) (by omega) (fun _ => hi) g.enough (g.placed i)

theorem answers (g : GateExpr 1) (r : Nat) (hi : i < (n+2)^r) :
    Address.Answers n (g.width r n) (g.budget r n) (g.query.program g.src) i (g.eval n (arg i)) :=
  (g.at_id r (Nat.le_refl _) hi).answers
    (Nat.lt_of_lt_of_le hi (Expr.fit_degree n (by unfold exponent; omega)))
    (param_fits n (by unfold exponent; omega)) (log_budget ..)

theorem run (g : GateExpr 1) (r : Nat) (hi : i < (n+2)^r) (q : Option Bool) :
    let w := g.width r n
    let a := g.eval n (arg i)
    Run g.gen.step g.gen.cost (g.budget r n) (g.gen.start (parameter n) q (word w i))
      (g.gen.stop a.tag (a.out w q)) := (g.answers r hi q).compile

theorem exact_peak (g : GateExpr 1) (r : Nat) (hi : i < (n+2)^r) (q : Option Bool) :
    let w := g.width r n
    let a := g.eval n (arg i)
    let initial := g.gen.start (parameter n) q (word w i)
    ∃ t, Run.iter g.gen.step initial t = some (g.gen.stop a.tag (a.out w q)) ∧
      Run.peak g.gen.step g.gen.cost initial t = g.regs*w+1 := by
  have h : Yields (num (parameter n)) (g.width r n) g.query (start g.src i) (g.eval n (arg i)) := by
    rw [parameter_value]
    exact g.at_id r (Nat.le_refl _) hi
  exact h.exact_peak (Nat.lt_of_lt_of_le hi (Expr.fit_degree n (by unfold exponent; omega)))
    (by rw [parameter_value]; exact param_fits n (by unfold exponent; omega)) q

variable {family : Nat → Dag}

/-- A purely extensional specification of the valid gate numbers suffices;
    the register program and the space polynomial are not hypotheses. -/
theorem uniform_of_le (g : GateExpr 1) (r : Nat) (h : g.exponent r ≤ k)
    (hg : ∀ n, (family n).size ≤ (n+2)^r) (hx : ∀ n, (family n).inputs ≤ (n+2)^r)
    (he : ∀ n i, i < (family n).size → g.eval n (arg i) = (family n).gate i) :
    LogUniform g.gen family k (g.regs*k+1) := by
  have hr : r ≤ k := by unfold exponent at h; omega
  have le (n : Nat) : (n+2)^r ≤ (n+2)^k := Nat.pow_le_pow_right (by omega) hr
  apply Query.uniform (by unfold exponent at h; omega)
    (fun n => Nat.le_trans (hg n) (le n)) (fun n => Nat.le_trans (hx n) (le n))
  intro n i hi
  rw [← he n i hi]
  exact g.at_id r h (Nat.lt_of_lt_of_le hi (hg n))

theorem uniform (g : GateExpr 1) (r : Nat) (hg : ∀ n, (family n).size ≤ (n+2)^r)
    (hx : ∀ n, (family n).inputs ≤ (n+2)^r)
    (he : ∀ n i, i < (family n).size → g.eval n (arg i) = (family n).gate i) :
    LogUniform g.gen family (g.exponent r) (g.regs*g.exponent r+1) :=
  g.uniform_of_le r (Nat.le_refl _) hg hx he

end GateExpr

namespace Expr
variable {k n i : Nat}

def idNo : Expr 1 := .var 0
def pin (e : Expr 1) : GateExpr 1 := .inp e
def stmt (e : Expr 1) : Stmt e.pin.regs := e.code (fun _ => e.pin.src) e.pin.dst
def address (e : Expr 1) : Cmd := e.stmt.address e.pin.src e.pin.dst

theorem writes (e : Expr 1) (r : Nat) (h : e.pin.exponent r ≤ k) (hi : i < (n+2)^r) :
    Writes n (k * sizeBits n) e.stmt (start e.pin.src i) e.pin.dst (e.eval n (arg i)) := by
  change max 1 (max r (e.degree r)) ≤ k at h
  exact e.runs r (by omega) (by omega) (fun _ => hi) _ _ _ e.pin.enough (e.pin.placed i)

theorem sends (e : Expr 1) (r : Nat) (hi : i < (n+2)^r) :
    Address.Sends n (e.pin.width r n) (e.pin.budget r n) e.address i (e.eval n (arg i)) := by
  obtain ⟨t, ht, et, _⟩ := e.writes r (Nat.le_refl _) hi
  rw [← et]
  exact ht.sends e.pin.dst
    (Nat.lt_of_lt_of_le hi (fit_degree n (by unfold GateExpr.exponent; omega)))
    (param_fits n (by unfold GateExpr.exponent; omega)) (log_budget ..)

/-- Return an address using the `.inp` convention of `Boot`. -/
def Returns (e : Expr 1) (r n i u : Nat) : Prop :=
  let M := e.pin.gen
  let w := e.pin.width r n
  Run M.step M.cost (e.pin.budget r n) (M.start (parameter n) none (word w i)) (M.stop .inp (word w u))

theorem returns (e : Expr 1) (r : Nat) (hi : i < (n+2)^r) :
    e.Returns r n i (e.eval n (arg i)) := e.pin.run r hi none

end Expr

#print axioms GateExpr.at_id
#print axioms GateExpr.exact_peak
#print axioms GateExpr.uniform
#print axioms Expr.sends
#print axioms Expr.returns

end CCV.IndexExpr
