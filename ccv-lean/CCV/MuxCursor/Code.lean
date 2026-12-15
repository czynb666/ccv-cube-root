import CCV.TreeCursor.Uniform

namespace CCV.MuxCursor
open TreeCursor Replay Registers Sharing IndexExpr

/-- A fixed loop packaged with the exponent used for its loop-head invariant.
    The compiler accounts separately for scratch and every intermediate. -/
structure Code where
  arity : Nat
  body : Loop arity
  radius : Nat

namespace Code

variable (a : Code)

def exponent := a.body.degree a.radius
def budget := a.body.regs * a.exponent + 1
def gen := a.body.gen
def width (z : Nat) := a.exponent * sizeBits z
def space (z : Nat) := a.budget * sizeBits z

def Spec (z i : Nat) (g : Gate) : Prop :=
  i < (z+2)^a.radius ∧ a.body.Returns a.radius z g (a.body.initial z i)

theorem radius_le : a.radius ≤ a.exponent := by unfold exponent Loop.degree; omega
theorem positive : 0 < a.exponent := by unfold exponent Loop.degree; omega

variable {a} {z i k : Nat} {g : Gate}

theorem Spec.yields (h : a.Spec z i g) (hk : a.exponent ≤ k) :
    Yields z (k * sizeBits z) a.body.query (start a.body.src i) g :=
  Loop.at_id hk h.1 h.2

theorem Spec.runs_of_le (h : a.Spec z i g) (hk : a.exponent ≤ k) :
    GateRuns a.gen (parameter z) (k * sizeBits z) ((a.body.regs*k+1) * sizeBits z) i g := by
  have he : Yields (num (parameter z)) (k * sizeBits z) a.body.query (start a.body.src i) g := by
    rw [parameter_value]; exact h.yields hk
  exact fun _ => he.run (Nat.lt_of_lt_of_le h.1 (Expr.fit_degree z (Nat.le_trans a.radius_le hk)))
    (by rw [parameter_value]; exact param_fits z (Nat.lt_of_lt_of_le a.positive hk)) (log_budget ..)

theorem Spec.runs (h : a.Spec z i g) :
    GateRuns a.gen (parameter z) (a.width z) (a.space z) i g := h.runs_of_le (Nat.le_refl _)

theorem Spec.exact_peak (h : a.Spec z i g) (q : Option Bool) :
    let s := a.gen.start (parameter z) q (word (a.width z) i)
    ∃ t, Run.iter a.gen.step s t = some (a.gen.stop g.tag (g.out (a.width z) q)) ∧
      Run.peak a.gen.step a.gen.cost s t = a.body.regs*a.width z+1 :=
  Loop.exact_peak (Nat.le_refl _) h.1 h.2 q

theorem uniform {family : Nat → Dag} (a : Code) (r : Nat) (hr : r ≤ a.radius)
    (size : ∀ z, (family z).size ≤ (z+2)^r) (inputs : ∀ z, (family z).inputs ≤ (z+2)^r)
    (spec : ∀ z i, i < (family z).size → a.Spec z i ((family z).gate i)) :
    LogUniform a.gen family a.exponent a.budget := by
  have le (z : Nat) : (z+2)^r ≤ (z+2)^a.exponent :=
    Nat.pow_le_pow_right (by omega) (Nat.le_trans hr a.radius_le)
  exact ⟨fun z => Nat.le_trans (size z) (le z), fun z => Nat.le_trans (inputs z) (le z),
    fun z i hi => (spec z i hi).runs⟩

def ofPatch (a : Patch) (r : Nat) : Code := ⟨6, a.machine, a.radius r⟩

theorem patch_spec {a : Patch} {r : Nat} (h : a.Matches z i g) (hi : i < (z+2)^r) :
    (ofPatch a r).Spec z i g :=
  ⟨Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..)), h.returns hi⟩

#print axioms Spec.runs_of_le
#print axioms Spec.exact_peak
#print axioms uniform

end Code
end CCV.MuxCursor
