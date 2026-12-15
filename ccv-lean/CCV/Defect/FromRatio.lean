import CCV.Defect.Circuit
import CCV.Ratio.Main

namespace CCV.Defect

/-- Original weights are not the ones used for the coefficient calculation. -/
def Gate.shape : Gate → Ratio.Row
  | .src true => .plus
  | .src false => .minus
  | .recip a => .inv a
  | .avg a b _ => .avg a b

def shapes (G : Net) (v : Nat) := (G v).shape

def taylor (G : Net) (m B : Nat) (q : Values) : Values :=
  let c := Ratio.coeffs B m (shapes G) q
  fun v => Ratio.poly B (c v)

variable {G : Net} {m B : Nat}

theorem Ordered.topo (hg : Ordered G m) : Ratio.Topo m (shapes G) := by
  intro v hv
  have h := hg v hv
  unfold shapes
  cases e : G v with
  | src b => cases b <;> exact True.intro
  | recip a => rw [e] at h; exact h
  | avg a b p => rw [e] at h; exact ⟨h.1, h.2.1⟩

theorem shape_eval (g : Gate) (q : Rat) (s : Values) :
    Ratio.Row.eval (9/8) (8/9) (fun a => 1/a) Ratio.mix q s g.shape = g.ratio q s := by
  cases g with
  | src b => cases b <;> rfl
  | recip _ | avg _ _ _ => rfl

theorem taylor_pointwise (hg : Ordered G m) (B : Nat) :
    Pointwise G m B (taylor G m B) := by
  intro q hq
  obtain ⟨s, hs⟩ := Ratio.pointwise B hg.topo q hq
  refine ⟨s, fun v hv => ?_⟩
  obtain ⟨he, h⟩ := hs v hv
  exact ⟨he.trans (shape_eval (G v) (q v) s), h.lo, h.hi, h.lower, h.upper⟩

/-- An alternative coefficient implementation can be verified just by its
finite row equations, without assuming any of the analytic estimates. -/
theorem pointwise_of_equations (hg : Ordered G m) {C : Values → Nat → Ratio.Seq}
    (hc : ∀ q : Values, (∀ v, v < m → 0 ≤ q v ∧ q v ≤ 1) → ∀ v, v < m →
      Ratio.Equation B (C q) v (q v) (shapes G v)) :
    Pointwise G m B (fun q v => Ratio.poly B (C q v)) := by
  intro q hq
  obtain ⟨s, hs⟩ := taylor_pointwise hg B q hq
  refine ⟨s, fun v hv => ?_⟩
  simp only [Ratio.poly_unique hg.topo (hc q hq) hv]
  exact hs v hv

#print axioms taylor
#print axioms taylor_pointwise
#print axioms pointwise_of_equations

end CCV.Defect
