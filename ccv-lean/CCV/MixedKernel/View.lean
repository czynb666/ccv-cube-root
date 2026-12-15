import CCV.MixedKernel.Grid

namespace CCV.MixedKernel
open CCV.Sharing CCV.MixedCoefficients CCV.MixedCoefficients.Ports CCV.MixedClear
open CCV.MixedTensor (start address_level)

/-- A single parent's complete table. Each matrix serves all output
    coordinates and every order, and Q retains the order of its arguments. -/
structure Table (k : Nat) where
  zero : Port
  A : Nat → Matrix (k+1)
  Q : Nat → Nat → Matrix (k+1)

structure TableAt {k : Nat} (v : Trace) (ρ : Env) (s d B : Nat) (o : Table k)
    (p : FMat (k+1)) : Prop where
  zero : Entry v ρ s d B o.zero fzero
  A : ∀ h, h < k+1 → MatrixAt v ρ s d B (o.A h) (mkernel p (mbasis k h) (minv p))
  Q : ∀ h, h < k+1 → ∀ w, w < k+1 →
    MatrixAt v ρ s d B (o.Q h w) (mkernel p (mbasis k h) (mbasis k w))

variable {k : Nat}

def Table.linear (o : Table k) (h c : Nat) := Ports.coord o.zero (o.A h) c
def Table.quad (o : Table k) (h w c : Nat) := Ports.coord o.zero (o.Q h w) c

/-- The static support relation, not a run-time address decoder. -/
def InA (P k t a r : Nat) := ∃ h, h < k+1 ∧ r = start P k t a + h
def InQ (P k t a i r l : Nat) := ∃ e, e < t ∧ InA P k (t-e-1) a r ∧ InA P k e i l

/-- Every nonzero slot and the complement are certified against the
    *unreduced* fraction in the row. The caller need not compute a sign. -/
structure SliceAt (v : Trace) (ρ : Env) (s d B : Nat) (o : Table k)
    (P t a i c : Nat) (f : FSlice) : Prop where
  u : Entry v ρ s d B o.zero f.u
  A : ∀ h, h < k+1 → Entry v ρ s d B (o.linear h c) (f.A (start P k t a + h))
  Q : ∀ e, e < t → ∀ h, h < k+1 → ∀ w, w < k+1 → Entry v ρ s d B (o.quad h w c)
    (f.Q (start P k (t-e-1) a + h) (start P k e i + w))
  A0 : ∀ r, ¬InA P k t a r → Entry v ρ s d B o.zero (f.A r)
  Q0 : ∀ r l, ¬InQ P k t a i r l → Entry v ρ s d B o.zero (f.Q r l)

variable {v : Trace} {ρ : Env} {s d B P i a t c j : Nat} {o : Table k}
  {Y : Nat → FMat (k+1)}

private theorem in_block {r : Nat} (h : start P k t a ≤ r ∧ r < start P k t a + (k+1)) :
    InA P k t a r := ⟨r - start P k t a, by omega, by omega⟩

theorem TableAt.row (h : TableAt v ρ s d B o (Y a)) (hi : i < P) (j t c : Nat) :
    SliceAt v ρ s d B o P t a i c
      (MixedCoefficients.row j Y P t i c (some (.un .inv a))) := by
  refine ⟨h.zero, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hx : start P k t a ≤ start P k t a + u ∧
        start P k t a + u < start P k t a + (k+1) := by omega
    simp only [MixedCoefficients.row, fparent, fblock, ite_eq_left hx, Nat.add_sub_cancel_left]
    exact (h.A u hu).coord h.zero c
  · intro e he u hu w hw
    have hl : (start P k e i + w)/(P*(k+1)) = e := Nat.succ.inj (address_level hi hw)
    have hx : start P k (t-e-1) a ≤ start P k (t-e-1) a + u ∧
        start P k (t-e-1) a + u < start P k (t-e-1) a + (k+1) := by omega
    have hy : start P k e i ≤ start P k e i + w ∧
        start P k e i + w < start P k e i + (k+1) := by omega
    simp only [MixedCoefficients.row, fconvolution, fpairs, hl, ite_eq_left he, fblock,
      ite_eq_left hx, ite_eq_left hy, Nat.add_sub_cancel_left]
    exact (h.Q u hu w hw).coord h.zero c
  · intro r hr
    simp only [MixedCoefficients.row, fparent, fblock]
    split
    · exact False.elim (hr (in_block (by assumption)))
    · exact h.zero
  · intro r l hr
    simp only [MixedCoefficients.row, fconvolution, fpairs, fblock]
    split
    next he =>
      split
      next hx =>
        split
        next hy => exact False.elim (hr ⟨_,he,in_block hx,in_block hy⟩)
        · exact h.zero
      · exact h.zero
    · exact h.zero

#print axioms TableAt.row

end CCV.MixedKernel
