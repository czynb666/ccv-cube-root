import CCV.MixedOut.ChecksTerms

namespace CCV.MixedOut

open MixedSchedule Sharing

variable {P n a z d : Nat} {v : Trace} {ρ : Env} {emit : Compiler}

namespace Checks

def bothB (emit : Compiler) (P : Nat) (addr : Readout.Address n) (x y : Comparison n) :
    Build Nat :=
  seqB (cmpB emit P addr x.left x.right) fun s =>
  seqB (cmpB emit P addr y.left y.right) fun t =>
  patch 1 (.and (.var s) (.var t)) id

def lanesB (emit : Compiler) (P : Nat) (addr : Readout.Address n) (f : Fin n → Comparison n) :
    Build (Fin n → Nat) :=
  seqB (parB n (cmpN P n) fun j =>
    if h : j < n then
      let x := f ⟨j,h⟩
      cmpB emit P addr x.left x.right
    else pureB 0) fun r => pureB (fun i => r i.val)

variable {addr : Readout.Address n} {u : Cell P n}

/-- Advancing the allocation does not change the depth of a row input. -/
private theorem later (hu : RowWires v ρ z d u addr) (m : Nat) : RowWires v ρ (z+m) d u addr :=
  fun i => (hu i).mono (Nat.le_add_right ..) (Nat.le_refl _)

private theorem both_spec (hc : CompareLaw emit) (hu : RowWires v ρ z d u addr)
    (x y : Comparison n) : Spec v z (bothB emit P addr x y) (cmpN P n + (cmpN P n + slots 1))
      fun r => Bit v ρ (z+(cmpN P n + (cmpN P n + slots 1))) (d+checksD P n) r
        (.lit (x.eval u && y.eval u)) := by
  rw [bothB, ← Nat.add_assoc z, ← Nat.add_assoc (z+cmpN P n)]
  refine Spec.seq (hc hu x.left x.right) ?_
  intro s hs
  refine Spec.seq (hc (later hu (cmpN P n)) y.left y.right) ?_
  intro t ht
  have hm : Models v ρ (z+cmpN P n+cmpN P n) (d+cmpD P n) id (.and (.var s) (.var t))
      (.and (.lit (x.eval u)) (.lit (y.eval u))) :=
    .and (.var (hs.mono (Nat.le_add_right ..) (Nat.le_refl _))) (.var ht)
  exact (patch_spec hm (Nat.le_refl 1)).map fun _ h => ⟨h.lt,h.eval,h.depth⟩

private theorem lanes_spec (hc : CompareLaw emit) (hu : RowWires v ρ z d u addr)
    (f : Fin n → Comparison n) : Spec v z (lanesB emit P addr f) (n * cmpN P n)
      fun r => ∀ i, Bit v ρ (z+n*cmpN P n) (d+cmpD P n) (r i) (.lit ((f i).eval u)) := by
  let T (j r : Nat) := ∀ h : j < n, Bit v ρ (z+n*cmpN P n) (d+cmpD P n) r
    (.lit ((f ⟨j,h⟩).eval u))
  refine Spec.seq (m := 0) (Spec.par T ?_) (fun _ hr => Spec.pure fun i => hr i.val i.isLt i.isLt)
  intro j hj
  simp only [dite_eq_left hj]
  let x := f ⟨j,hj⟩
  refine (hc (later hu (j*cmpN P n)) x.left x.right).map ?_
  intro _ hr _
  refine hr.mono ?_ (Nat.le_refl _)
  rw [Nat.add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _

end Checks

open Checks

/-- Two scalar tests with one conjunction, then independent P and Q banks. -/
def checksB (emit : Compiler) (P : Nat) {a : Nat} (addr : Readout.Address (a+1)) :
    Build (Readout.Tests (a+1) Nat) :=
  seqB (bothB emit P addr (first a) (second a)) fun b =>
  seqB (lanesB emit P addr p) fun ps =>
  seqB (lanesB emit P addr q) fun qs => pureB ⟨b,ps,qs⟩

theorem checks_size (he : ∀ (P : Nat) {n k : Nat} (addr : Readout.Address n) (x : Term n k)
    (z : Nat), (emit P addr x z).size = wordN P n k)
    (P : Nat) {a : Nat} (addr : Readout.Address (a+1)) (z : Nat) :
    (checksB emit P addr z).size = checksN P (a+1) := by
  simp only [checksB, bothB, lanesB, cmpB, seqB, parB, pureB, patch, sleB, he, Nat.add_zero,
    checksN, cmpN, sleN]

theorem checks_spec {u : Cell P (a+1)} {addr : Readout.Address (a+1)}
    (hc : CompareLaw emit) (hu : RowWires v ρ z d u addr) :
    Spec v z (checksB emit P addr) (checksN P (a+1))
      (TestWires v ρ (z+checksN P (a+1)) (d+checksD P (a+1)) (Readout.tests u)) := by
  rw [checksB, checksN, ← values_eq, ← Nat.add_assoc z, ← Nat.add_assoc (z+_)]
  refine Spec.seq (both_spec hc hu (first a) (second a)) ?_
  intro b hb
  have hu' := later hu (cmpN P (a+1) + (cmpN P (a+1) + slots 1))
  refine Spec.seq (lanes_spec hc hu' p) ?_
  intro ps hp
  refine Spec.seq (m := 0) (lanes_spec hc (later hu' ((a+1)*cmpN P (a+1))) q) ?_
  intro qs hq
  have hd : d+cmpD P (a+1) ≤ d+checksD P (a+1) := Nat.add_le_add_left (Nat.le_add_right ..) _
  exact Spec.pure ⟨hb.mono (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)) (Nat.le_refl _),
    fun i => (hp i).mono (Nat.le_add_right ..) hd, fun i => (hq i).mono (Nat.le_refl _) hd⟩

#print axioms checks_size
#print axioms checks_spec

end CCV.MixedOut
