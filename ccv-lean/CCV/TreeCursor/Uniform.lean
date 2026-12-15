import CCV.TreeCursor.Balanced
import CCV.TreeCursor.Lower

namespace CCV.TreeCursor.Patch
open Registers Replay Sharing IndexExpr

variable (p : Patch)

def exponent (r : Nat) := p.machine.degree (p.radius r)
def budget (r : Nat) := p.machine.regs * p.exponent r + 1
def gen : Gen := p.machine.gen

theorem le_exponent (r : Nat) : r ≤ p.exponent r := by
  unfold exponent Loop.degree radius
  omega

theorem pos_exponent (r : Nat) : 0 < p.exponent r := by
  unfold exponent Loop.degree
  omega

variable {p} {r n k i : Nat} {g : Gate}

theorem Matches.yields (h : p.Matches n i g) (hi : i < (n+2)^r) (hk : p.exponent r ≤ k) :
    Yields n (k * sizeBits n) p.machine.query (start p.machine.src i) g :=
  Loop.at_id hk (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..)))
    (h.returns hi)

theorem Matches.runs (h : p.Matches n i g) (hi : i < (n+2)^r) :
    GateRuns p.gen (parameter n) (p.exponent r * sizeBits n) (p.budget r * sizeBits n) i g := by
  have e : Yields (num (parameter n)) (p.exponent r * sizeBits n) p.machine.query
      (start p.machine.src i) g := by
    rw [parameter_value]
    exact h.yields hi (Nat.le_refl _)
  exact fun _ => e.run (Nat.lt_of_lt_of_le hi (Expr.fit_degree n (p.le_exponent r)))
    (by rw [parameter_value]; exact param_fits n (p.pos_exponent r)) (log_budget ..)

theorem Matches.exact_peak (h : p.Matches n i g) (hi : i < (n+2)^r) (q : Option Bool) :
    let w := p.exponent r * sizeBits n
    let s := p.gen.start (parameter n) q (word w i)
    ∃ t, Run.iter p.gen.step s t = some (p.gen.stop g.tag (g.out w q)) ∧
      Run.peak p.gen.step p.gen.cost s t = p.machine.regs*w+1 :=
  Loop.exact_peak (Nat.le_refl _) (Nat.lt_of_lt_of_le hi
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..))) (h.returns hi) q

/-- The descriptor, source bus and height are proof-side data. The finite
    generator sees only `parameter n` and the absolute address. -/
theorem walk_runs {src : Bus} {cut h : Nat} {f : Nat → Words.Expr}
    (active : p.bypass.eval n (arg i) = 0) (cells : p.cells.eval n (arg i) = slots h)
    (pos : p.pos.eval n (arg i) < slots h) (leaf : p.Leaves n i src cut f)
    (hi : i < (n+2)^r) :
    GateRuns p.gen (parameter n) (p.exponent r * sizeBits n) (p.budget r * sizeBits n) i
      (Cursor.walk (Cursor.view src) h
        (Encoding.Circuit.clip cut (Fold.tree p.conj (p.len.eval n (arg i)) f))
        (p.base.eval n (arg i)) (p.pos.eval n (arg i))) :=
  (matches_walk active cells pos leaf).runs hi

/-- A compositional uniformity rule. No assumption concerns machine steps,
    memory, an iteration count, or a precomputed tree. -/
theorem uniform {family : Nat → Dag} (p : Patch) (r : Nat)
    (size : ∀ n, (family n).size ≤ (n+2)^r) (inputs : ∀ n, (family n).inputs ≤ (n+2)^r)
    (spec : ∀ n i, i < (family n).size → p.Matches n i ((family n).gate i)) :
    LogUniform p.gen family (p.exponent r) (p.budget r) := by
  have le (n : Nat) : (n+2)^r ≤ (n+2)^p.exponent r :=
    Nat.pow_le_pow_right (by omega) (p.le_exponent r)
  exact ⟨fun n => Nat.le_trans (size n) (le n), fun n => Nat.le_trans (inputs n) (le n),
    fun n i hi => (spec n i hi).runs (Nat.lt_of_lt_of_le hi (size n))⟩

#print axioms Matches.yields
#print axioms Matches.runs
#print axioms Matches.exact_peak
#print axioms walk_runs
#print axioms uniform

end CCV.TreeCursor.Patch
