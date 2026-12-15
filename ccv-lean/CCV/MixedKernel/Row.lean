import CCV.MixedKernel.View
import CCV.MixedKernel.Solve

namespace CCV.MixedKernel
open CCV.Sharing CCV.MixedCoefficients CCV.MixedCoefficients.Ports CCV.MixedClear

variable {k : Nat}

private def batchB (N : Nat) (zero : Port) (A : Nat → Build (Matrix (k+1)))
    (Q : Nat → Nat → Build (Matrix (k+1))) : Build (Table k) :=
  seqB (parB (k+1) N A) fun a =>
  seqB (parB (k+1) ((k+1)*N) fun h => parB (k+1) N (Q h)) fun q =>
  pureB ⟨zero,a,q⟩

private def batchN (n N : Nat) := n*N+n*(n*N)

private theorem batch_size (N : Nat) (zero : Port) (A : Nat → Build (Matrix (k+1)))
    (Q : Nat → Nat → Build (Matrix (k+1))) (s : Nat) :
    (batchB N zero A Q s).size = batchN (k+1) N := rfl

/-- One determinant and one exact inverse feed the entire table. The
    k+1 linear and (k+1)^2 quadratic products occupy disjoint gate ranges. -/
def termsB (B : Nat) (g : Grid k) (det : Port) (inv : Matrix (k+1)) : Build (Table k) :=
  let term := fun h V => mkernelFromB B g.zero g.parent det (g.basis h) V
  batchB (mkernelFromN B (k+1)) g.zero (fun h => term h inv) (fun h w => term h (g.basis w))

def termsN (B n : Nat) := batchN n (mkernelFromN B n)

@[simp] theorem terms_size (B : Nat) (g : Grid k) (det : Port) (inv : Matrix (k+1)) (s : Nat) :
    (termsB B g det inv s).size = termsN B (k+1) := batch_size ..

variable {v : Trace} {ρ : Env} {s d B b : Nat} {g : Grid k} {p : FMat (k+1)}
  {x : Spin.Mat (k+1)} {det : Port} {inv : Matrix (k+1)}

private theorem batch_spec {N D : Nat} {zero : Port} {A : Nat → Build (Matrix (k+1))}
    {Q : Nat → Nat → Build (Matrix (k+1))} (hz : Entry v ρ s d B zero fzero)
    (ha : ∀ h, h < k+1 → ∀ l, s ≤ l → Spec v l (A h) N (fun u =>
      MatrixAt v ρ (l+N) (d+D) B u (mkernel p (mbasis k h) (minv p))))
    (hq : ∀ h, h < k+1 → ∀ w, w < k+1 → ∀ l, s ≤ l → Spec v l (Q h w) N (fun u =>
      MatrixAt v ρ (l+N) (d+D) B u (mkernel p (mbasis k h) (mbasis k w)))) :
    Spec v s (batchB N zero A Q) (batchN (k+1) N) (fun o =>
      TableAt v ρ (s+batchN (k+1) N) (d+D) B o p) := by
  let endPos := s+batchN (k+1) N
  have ea : s+(k+1)*N ≤ endPos := by unfold endPos batchN; omega
  have eq : s+(k+1)*N+(k+1)*((k+1)*N) ≤ endPos := by unfold endPos batchN; omega
  refine Spec.seq (Spec.par (fun h o => MatrixAt v ρ endPos (d+D) B o
    (mkernel p (mbasis k h) (minv p))) ?_) ?_
  · intro h hh
    apply (ha h hh _ (Nat.le_add_right ..)).map
    exact fun _ ho => advance ho (Nat.le_trans (Mantissa.end_lane hh s N) ea) (Nat.le_refl _)
  intro a hA
  refine Spec.seq (m := 0) (Spec.par (fun h (o : Nat → Matrix (k+1)) => ∀ w, w < k+1 →
    MatrixAt v ρ endPos (d+D) B (o w) (mkernel p (mbasis k h) (mbasis k w))) ?_) ?_
  · intro h hh
    apply Spec.par (fun w o => MatrixAt v ρ endPos (d+D) B o (mkernel p (mbasis k h) (mbasis k w)))
    intro w hw
    have eh := Nat.le_trans (Mantissa.end_lane hh (s+(k+1)*N) ((k+1)*N)) eq
    apply (hq h hh w hw _ (by omega)).map
    exact fun _ ho => advance ho (Nat.le_trans (Mantissa.end_lane hw _ N) eh) (Nat.le_refl _)
  · exact fun _ hQ => Spec.pure ⟨hz.mono (Nat.le_add_right ..) (Nat.le_add_right ..), hA, hQ⟩

theorem terms_spec (hn : 3 ≤ k+1) (hw : Fits k b B) (hg : GridAt v ρ s d B g p)
    (gp : MGood b p x) (ha : 0 < p.a.num) (hd : 0 < (mdet p).num)
    (ht : Entry v ρ s d B det (mdet p)) (hi : MatrixAt v ρ s d B inv (minv p)) :
    Spec v s (termsB B g det inv) (termsN B (k+1)) (fun o =>
      TableAt v ρ (s+termsN B (k+1)) (d+mkernelFromD B (k+1)) B o p) := by
  unfold termsB termsN
  refine batch_spec hg.zero ?_ ?_
  · intro h hh l hs
    have h' := hg.mono hs (Nat.le_refl d)
    exact mkernelFrom_spec hn hw.linear h'.zero h'.parent (h'.basis h hh)
      (advance hi hs (Nat.le_refl _)) gp (good_basis k h) gp.inv ha hd (ht.mono hs (Nat.le_refl _))
  · intro h hh w hw' l hs
    have h' := hg.mono hs (Nat.le_refl d)
    exact mkernelFrom_spec hn hw.quad h'.zero h'.parent (h'.basis h hh) (h'.basis w hw')
      gp (good_basis k h) (good_basis k w) ha hd (ht.mono hs (Nat.le_refl _))

def tableB (B : Nat) (g : Grid k) : Build (Table k) :=
  seqB (mdetB B g.zero g.parent) fun det =>
  seqB (minvFromB B g.zero g.parent det) (termsB B g det)

def tableN (B n : Nat) := mdetN B n + (minvFromN B n + termsN B n)
def tableD (B n : Nat) := mdetD B n + (minvFromD B n + mkernelFromD B n)

@[simp] theorem table_size (B : Nat) (g : Grid k) (s : Nat) :
    (tableB B g s).size = tableN B (k+1) := by
  simp only [tableB, tableN, seqB, mdet_size, minvFrom_size, terms_size]

theorem table_spec (hn : 3 ≤ k+1) (hw : Fits k b B) (hg : GridAt v ρ s d B g p)
    (gp : MGood b p x) (ha : 0 < p.a.num) (hd : 0 < (mdet p).num) :
    Spec v s (tableB B g) (tableN B (k+1)) (fun o =>
      TableAt v ρ (s+tableN B (k+1)) (d+tableD B (k+1)) B o p) := by
  rw [tableN, tableD, ← Nat.add_assoc s, ← Nat.add_assoc (s+mdetN B (k+1)),
    ← Nat.add_assoc d, ← Nat.add_assoc (d+mdetD B (k+1))]
  refine Spec.seq (mdet_spec hn hw.det hg.zero hg.parent gp) ?_
  intro det ht
  have h := hg.mono (Nat.le_add_right s (mdetN B (k+1))) (Nat.le_add_right d (mdetD B (k+1)))
  refine Spec.seq (minvFrom_spec hw.inv h.zero h.parent gp hd ht) ?_
  intro inv hi
  have hs := Nat.le_add_right (s+mdetN B (k+1)) (minvFromN B (k+1))
  have he := Nat.le_add_right (d+mdetD B (k+1)) (minvFromD B (k+1))
  exact terms_spec hn hw (h.mono hs he) gp ha hd (ht.mono hs he) hi

def rowB (B W k p : Nat) (src : Nat → Bus) := seqB (gridB B W k p src) (tableB B)
def rowN (B k : Nat) := gridN B k + tableN B (k+1)
def rowD (B k : Nat) := gridD B k + tableD B (k+1)

@[simp] theorem row_size (B W k p : Nat) (src : Nat → Bus) (s : Nat) :
    (rowB B W k p src s).size = rowN B k := by
  simp only [rowB, rowN, seqB, grid_size, table_size]

theorem row_spec {W p h : Nat} {w : WordsIn k} {src : Nat → Bus} {y : Spin.Coordinates.Data k}
    (hn : 3 ≤ k+1) (hw : entryBits k p b h ≤ B) (hW : 0 < W) (hW' : W ≤ B+2)
    (hu : Stored p b w y) (hs : WordsAt v ρ s d W src w)
    (hpos : 0 < (load p w).a.num ∧ 0 < (mdet (load p w)).num) :
    Spec v s (rowB B W k p src) (rowN B k) (fun o =>
      TableAt v ρ (s+rowN B k) (d+rowD B k) B o (load p w)) := by
  have hf := fits_entries hw
  rw [rowN, rowD, ← Nat.add_assoc s, ← Nat.add_assoc d]
  refine Spec.seq (grid_spec hW hW' hf.parent hu hs) ?_
  exact fun _ hg => table_spec hn hf hg (good_load hu) hpos.1 hpos.2

#print axioms terms_spec
#print axioms table_spec
#print axioms row_size
#print axioms row_spec

end CCV.MixedKernel
