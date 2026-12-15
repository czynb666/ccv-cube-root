import CCV.MixedInvRoute.Base
import CCV.MixedKernel.View

namespace CCV.MixedInvRoute
open MixedCoefficients MixedKernel MixedClear Sharing
open MixedTensor (start onFlat_at block_level)

variable {P k t i a c j : Nat}

theorem Col.parent_lt (q : Col) (hP : 0 < P) : q.parent P k < P :=
  (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr
    (Nat.mod_lt q.first (Nat.mul_pos hP (Nat.succ_pos k)))

private theorem offset_lt {x r : Nat} (h : x ≤ r ∧ r < x + (k+1)) : r-x < k+1 := by
  omega

/-- The first leg of either kind of column determines the only possible
    parent, independently of the order or the old numerical data. -/
theorem Col.miss (q : Col) {Y : Nat → FMat (k+1)} (ha : a < P) (hne : a ≠ q.parent P k) :
    q.read (MixedCoefficients.row j Y P t i c (some (.un .inv a))) = fzero := by
  have outside (u : Nat) : ¬ (start P k u a ≤ q.first ∧ q.first < start P k u a + (k+1)) := by
    intro hr
    have hx := onFlat_at (t := u) (fun _ b _ => b) ha (offset_lt hr)
    rw [Nat.add_sub_of_le hr.1] at hx
    exact hne hx.symm
  cases q with
  | A r =>
    simp only [Col.read, MixedCoefficients.row, fparent, fblock]
    exact ite_eq_right (outside t)
  | Q r l =>
    simp only [Col.read, MixedCoefficients.row, fconvolution, fpairs, fblock]
    split
    · exact ite_eq_right (outside (t-l/(P*(k+1))-1))
    · rfl

/-- Static aliases only. In Q the second address fixes the convolution
    order; both legs must land in their respective blocks. -/
def Col.port (q : Col) (P t i c : Nat) (o : Table k) : Port :=
  let a := q.parent P k
  match q with
  | .A r =>
    let x := start P k t a
    if x ≤ r ∧ r < x + (k+1) then o.linear (r-x) c else o.zero
  | .Q r l =>
    let e := l / (P*(k+1))
    let x := start P k (t-e-1) a
    let y := start P k e i
    if e < t ∧ (x ≤ r ∧ r < x + (k+1)) ∧ (y ≤ l ∧ l < y + (k+1)) then
      o.quad (r-x) (l-y) c
    else o.zero

private theorem inA_bounds {r : Nat} (h : InA P k t a r) :
    start P k t a ≤ r ∧ r < start P k t a + (k+1) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨Nat.le_add_right .., Nat.add_lt_add_left hu _⟩

theorem Col.port_spec (q : Col) {v : Trace} {ρ : Env} {s d B : Nat} {o : Table k} {f : FSlice}
    (hi : i < P) (hs : SliceAt v ρ s d B o P t (q.parent P k) i c f) :
    Entry v ρ s d B (q.port P t i c o) (q.read f) := by
  cases q with
  | A r =>
    simp only [Col.port, Col.read]
    split
    next hr =>
      have hx := hs.A _ (offset_lt hr)
      rwa [Nat.add_sub_of_le hr.1] at hx
    next hr => exact hs.A0 r (fun h => hr (inA_bounds h))
  | Q r l =>
    simp only [Col.port, Col.read]
    split
    next h =>
      obtain ⟨he, hr, hl⟩ := h
      have hx := hs.Q _ he _ (offset_lt hr) _ (offset_lt hl)
      rwa [Nat.add_sub_of_le hr.1, Nat.add_sub_of_le hl.1] at hx
    next h =>
      apply hs.Q0 r l
      rintro ⟨e, he, hr, hl⟩
      have heq : l / (P*(k+1)) = e := Nat.succ.inj (block_level hi (inA_bounds hl))
      apply h
      rw [heq]
      exact ⟨he, inA_bounds hr, inA_bounds hl⟩

#print axioms Col.parent_lt
#print axioms Col.miss
#print axioms Col.port_spec

end CCV.MixedInvRoute
