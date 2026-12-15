import CCV.MixedKernel.Width

namespace CCV.MixedKernel
open CCV.Sharing CCV.MixedCoefficients CCV.MixedCoefficients.Ports CCV.MixedClear
open CCV.SeriesDag

/-- The only incoming numeric wires are the old scalar and the k free
    coordinates. All have the original signed width W. -/
structure WordsAt {k : Nat} (v : Trace) (ρ : Env) (s d W : Nat) (src : Nat → Bus)
    (w : WordsIn k) : Prop where
  a : Z v ρ s d W (src 0) w.1
  z : ∀ i : Fin k, Z v ρ s d W (src (i.val+1)) (w.2 i)

structure Grid (k : Nat) where
  zero : Port
  parent : Matrix (k+1)
  basis : Nat → Matrix (k+1)

structure GridAt {k : Nat} (v : Trace) (ρ : Env) (s d B : Nat) (g : Grid k)
    (p : FMat (k+1)) : Prop where
  zero : Entry v ρ s d B g.zero fzero
  parent : MatrixAt v ρ s d B g.parent p
  basis : ∀ i, i < k+1 → MatrixAt v ρ s d B (g.basis i) (mbasis k i)

variable {v : Trace} {ρ : Env} {s d s' d' B W k p b : Nat}

theorem GridAt.mono {g : Grid k} {P : FMat (k+1)} (h : GridAt v ρ s d B g P)
    (hs : s ≤ s') (hd : d ≤ d') : GridAt v ρ s' d' B g P :=
  ⟨h.zero.mono hs hd, advance h.parent hs hd, fun i hi => advance (h.basis i hi) hs hd⟩

private def assembleB (B W k : Nat) (zero one : Port) (den : Bus) (src : Nat → Bus) : Build (Grid k) :=
  seqB (loadB B W k zero den src) fun parent =>
  seqB (parB (k+1) (loadN B k) (fun i => basisB B k i zero one)) fun basis =>
  pureB ⟨zero,parent,basis⟩

private def assembleN (B k : Nat) := loadN B k + (k+1)*loadN B k

private theorem assemble_spec {zero one : Port} {den : Bus} {src : Nat → Bus} {w : WordsIn k}
    (hw : 0 < W) (hw' : W ≤ B+2) (hc : loadBits k p b ≤ B)
    (hu : ∀ i, (w.2 i).natAbs ≤ 2^b) (hz : Entry v ρ s d B zero fzero)
    (ho : Entry v ρ s d B one fone) (hd : U v ρ s d (B+2) den (2^p))
    (ha : WordsAt v ρ s d W src w) :
    Spec v s (assembleB B W k zero one den src) (assembleN B k) (fun g =>
      GridAt v ρ (s+assembleN B k) (d+loadD B k) B g (load p w)) := by
  have hk : k ≤ B := by unfold loadBits at hc; omega
  rw [assembleN, ← Nat.add_assoc s]
  refine Spec.seq (load_spec hw hw' hc hu hz hd ha.a ha.z) ?_
  intro parent hp
  refine Spec.seq (m := 0) (Spec.par (fun i u => MatrixAt v ρ (s+loadN B k+(k+1)*loadN B k)
    (d+loadD B k) B u (mbasis k i)) ?_) ?_
  · intro i hi
    have hs := Nat.le_trans (Nat.le_add_right s (loadN B k)) (Nat.le_add_right _ (i*loadN B k))
    apply (basis_spec hk (hz.mono hs (Nat.le_refl _)) (ho.mono hs (Nat.le_refl _)) i).map
    exact fun _ he => advance he (Mantissa.end_lane hi _ _) (Nat.le_refl _)
  · intro basis hb
    exact Spec.pure ⟨hz.mono (by omega) (Nat.le_add_right ..),
      advance hp (Nat.le_add_right ..) (Nat.le_refl _), hb⟩

/-- Build 0/1, 1/1 and 2^p internally. The input reconstruction and all
    basis vectors run at the same depth and use one shared zero port. -/
def gridB (B W k p : Nat) (src : Nat → Bus) : Build (Grid k) :=
  seqB (Ports.unitB B false) fun zero =>
  seqB (Ports.unitB B true) fun one =>
  seqB (Sharing.unitB (B+2) p) fun den => assembleB B W k zero one den src

private def literalN (B : Nat) := (B+2)+(B+2)
def gridN (B k : Nat) := literalN B + (literalN B + (unitN (B+2) + assembleN B k))
def gridD (B k : Nat) := unitD + loadD B k

@[simp] theorem grid_size (B W k p : Nat) (src : Nat → Bus) (s : Nat) :
    (gridB B W k p src s).size = gridN B k := by
  simp only [gridB, gridN, assembleB, assembleN, Ports.unitB, literalN, pairB, zlitB,
    seqB, parB, pureB, Nat.mul_one, Nat.add_zero, unitB_size, load_size]

theorem grid_spec {src : Nat → Bus} {w : WordsIn k} {y : Spin.Coordinates.Data k}
    (hw : 0 < W) (hw' : W ≤ B+2) (hc : loadBits k p b ≤ B)
    (hu : Stored p b w y) (ha : WordsAt v ρ s d W src w) :
    Spec v s (gridB B W k p src) (gridN B k) (fun g =>
      GridAt v ρ (s+gridN B k) (d+gridD B k) B g (load p w)) := by
  have he : p < B+2 := by unfold loadBits at hc; omega
  rw [gridN, gridD, ← Nat.add_assoc s, ← Nat.add_assoc (s+literalN B),
    ← Nat.add_assoc (s+literalN B+literalN B), ← Nat.add_assoc d]
  refine Spec.seq (unit_spec (ρ := ρ) (d := d) B false) ?_
  intro zero hz
  refine Spec.seq (unit_spec (ρ := ρ) (d := d) B true) ?_
  intro one ho
  refine Spec.seq (Mantissa.unit_number (ρ := ρ) (d := d) he) ?_
  intro den hd
  have hs := Nat.le_add_right (s+literalN B+literalN B) (unitN (B+2))
  have hs' := Nat.le_trans (Nat.le_add_right (s+literalN B) (literalN B)) hs
  have h0 := Nat.le_trans (Nat.le_add_right s (literalN B)) hs'
  have ht := Nat.le_add_right d unitD
  exact assemble_spec hw hw' hc (fun i => (hu.z i).2) (hz.mono hs' ht) (ho.mono hs ht) hd
    ⟨ha.a.mono h0 ht, fun i => (ha.z i).mono h0 ht⟩

theorem gridN_poly {B k : Nat → Nat} (hb : Poly B) (hk : Poly k) :
    Poly (fun i => gridN (B i) (k i)) := by
  have hw := hb.add (Poly.const 2)
  have lit := hw.add hw
  have hl := loadN_poly hb hk
  exact lit.add (lit.add (hw.resized.add (hl.add ((hk.add (Poly.const 1)).mul hl))))

theorem gridD_bound {L : Nat} (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) (hk : k+1 ≤ 2^L) :
    gridD B k ≤ 18*L^3 := by
  have hs := zsumD_quadratic (W := B+2) (n := k) hl
    ((Series.rounds_spec _ _).mpr (by omega)) ((Series.rounds_spec _ _).mpr (by omega))
  have hn := negD_bound hl hw
  have := Nat.pow_le_pow_right hl (by decide : 2 ≤ 3)
  have : 0 < L^3 := Nat.pow_pos hl
  unfold gridD unitD loadD
  omega

#print axioms grid_size
#print axioms grid_spec
#print axioms gridN_poly
#print axioms gridD_bound

end CCV.MixedKernel
