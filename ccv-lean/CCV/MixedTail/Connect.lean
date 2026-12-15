import CCV.MixedTail.Build
import CCV.MixedClear.Build
import CCV.MixedBridge.Transition

namespace CCV.MixedTail
open Sharing MixedSeries MixedDag MixedClear
open MixedBridge (SmallInput codes)
open Series (IVec Signed)

/-- Fraction ports and old signed words in, new signed grid codes out. -/
def codesB (m L b p w : Nat) (src : System Port) (os : Lines) : Build Lines :=
  seqB (runB m (L*m) b src) fun pair => advanceB m L b p w pair.1 pair.2 os

def codesN (m L b p w : Nat) := runN (L*m) b + advanceN m L b p w
def codesD (m L b p w : Nat) := runD (L*m) b + advanceD m L b p w

@[simp] theorem codesB_size (m L b p w : Nat) (src : System Port) (os : Lines) (s : Nat) :
    (codesB m L b p w src os s).size = codesN m L b p w := by
  simp only [codesB, seqB, run_size, advanceB_size, codesN]

theorem codesB_out (m L b p w : Nat) (src : System Port) (os : Lines) (s : Nat) :
    (codesB m L b p w src os s).out = ports m L b p w (s+runN (L*m) b) := by
  simp only [codesB, seqB, run_size, advanceB_out]

variable {v : Trace} {ρ : Env} {s h m L b p w : Nat} {src : System Port}
  {R : System Fraction} {F : System Rat} {os : Lines} {old : IVec}

theorem codes_spec (hb : SmallInput (L*m) b R) (hr : Presents (L*m) R F)
    (hf : Ordered m (L*m) F) (hs : Inputs v ρ s h (L*m) b src R) (ho : ZVec v ρ s h w m os old) :
    Spec v s (codesB m L b p w src os) (codesN m L b p w) (fun r =>
      ZVec v ρ (s+codesN m L b p w) (h+codesD m L b p w) (outWidth m L b p w) m r
        (codes m L (2^p) R old)) := by
  rw [codesB, codesN, codesD, ← Nat.add_assoc s, ← Nat.add_assoc h]
  refine Spec.seq (run_spec hb hr hf hs) ?_
  rintro _ ⟨ha,hz⟩
  exact advance_spec hr.positive ha hz (ho.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem codes_as {u : Nat} (hb : SmallInput (L*m) b R) (hr : Presents (L*m) R F)
    (hf : Ordered m (L*m) F) (hs : Inputs v ρ s h (L*m) b src R) (ho : ZVec v ρ s h w m os old)
    (hu : 0 < u) (hfit : ∀ i, i < m → Signed u (codes m L (2^p) R old i)) :
    Spec v s (resizeB (temp m L b p w) (codesB m L b p w src os)) (codesN m L b p w) (fun r =>
      ZVec v ρ (s+codesN m L b p w) (h+codesD m L b p w) u m r (codes m L (2^p) R old)) :=
  resize_spec (codes_spec hb hr hf hs ho) hu hfit

/-- Compare with the original rational solution, evaluated at `1/8`.
    A non-reduced presentation suffices; the old code need only represent its value. -/
theorem codes_exact {x y : Series.Seq} (hb : SmallInput (L*m) b R) (hr : Presents (L*m) R F)
    (hf : Ordered m (L*m) F) (hs : Inputs v ρ s h (L*m) b src R) (ho : ZVec v ρ s h w m os old)
    (hx : Solution (L*m) F x) (hy : ∀ i, i < m → Represents ⟨old i, 2^p⟩ (y i)) :
    Spec v s (codesB m L b p w src os) (codesN m L b p w) (fun r =>
      ZVec v ρ (s+codesN m L b p w) (h+codesD m L b p w) (outWidth m L b p w) m r
        (fun j => Spin.Grid.code (2^p) (atEighth m L x j (y j)))) := by
  apply (codes_spec (p := p) hb hr hf hs ho).map
  intro r hout i hi
  dsimp only
  rw [← advance_eq hr hf hx hi (v := old) (y := y) (hy i hi)]
  exact hout i hi

#print axioms codesB_size
#print axioms codesB_out
#print axioms codes_spec
#print axioms codes_as
#print axioms codes_exact

end CCV.MixedTail
