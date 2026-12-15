import CCV.MixedTail.Scale
import CCV.MixedTail.Dot
import CCV.MixedTail.Grid

namespace CCV.MixedTail
open Sharing SeriesDag MixedSeries MixedDag MixedClear
open Series (IVec Signed)

@[simp] theorem cellB_size (m L b p w : Nat) (a : Bus) (zs os : Lines) (y g : Bus) (j s : Nat) :
    (cellB m L b p w a zs os y g j s).size = cellN m L b p w := by
  simp only [cellB, seqB, parB, dotB_size, gridTwosB_size, cellN]

@[simp] theorem advanceB_size (m L b p w : Nat) (a : Bus) (zs os : Lines) (s : Nat) :
    (advanceB m L b p w a zs os s).size = advanceN m L b p w := by
  simp only [advanceB, seqB, parB, denomB_size, unitB_size, advanceN]

/-- Direct output addresses: neither the input buses nor the data enter the formula. -/
def ports (m L b p w s : Nat) : Lines := fun j =>
  let W := temp m L b p w
  let head := s + scaleN m L b p w + unitN W + j*cellN m L b p w
  gridRoot (head + (L+1)*scaleN m L b p w + zdotN W (L+1)) W

theorem advanceB_out (m L b p w : Nat) (a : Bus) (zs os : Lines) (s : Nat) :
    (advanceB m L b p w a zs os s).out = ports m L b p w s := by
  funext j i
  simp only [advanceB, cellB, seqB, parB, denomB_size, unitB_size, dotB_size, gridTwosB_root, ports]

variable {v : Trace} {ρ : Env} {s h m L b p w d j : Nat} {a y g : Bus}
  {zs os : Lines} {z old : IVec}

theorem cellB_spec (hj : j < m) (hd : 0 < d) (ha : U v ρ s h (width (L*m) b) a d)
    (hz : ZVec v ρ s h (width (L*m) b) (L*m) zs z) (ho : ZVec v ρ s h w m os old)
    (hy : U v ρ s h (temp m L b p w) y (2^p * base m L d))
    (hg : U v ρ s h (temp m L b p w) g (2^p)) (hl : Bit v ρ s h (g (p+1)) (.lit false)) :
    Spec v s (cellB m L b p w a zs os y g j) (cellN m L b p w) (fun r =>
      Z v ρ (s+cellN m L b p w) (h+cellD m L b p w) (outWidth m L b p w) r
        (advance m L d (2^p) z old j)) := by
  let W := temp m L b p w
  let N := scaleN m L b p w
  let H := scaleD m L b p w
  have hc : Spec v s (parB (L+1) N (coeffB m L b p w a j)) ((L+1)*N) (fun c =>
      ∀ t, t < L+1 → Z v ρ (s+(L+1)*N) (h+H) W (c t) (coeff m L d p j t : Int)) := by
    apply parZ
    intro t _
    exact coeffB_spec (ha.mono (Nat.le_add_right _ _) (Nat.le_refl _))
  dsimp only [cellB, cellN, cellD]
  rw [← Nat.add_assoc s, ← Nat.add_assoc h, ← Nat.add_assoc (s+_), ← Nat.add_assoc (h+_)]
  refine Spec.seq hc ?_
  intro c hc'
  have hs := Nat.le_add_right s ((L+1)*N)
  have hh := Nat.le_add_right h H
  refine Spec.seq (dotB_spec hj (ha.mono hs hh) (hz.mono hs hh) (ho.mono hs hh)
    (hl.mono hs hh) hc') ?_
  intro x hx
  exact grid_spec (a := restore m L d (2^p) z j (old j)) hx
    (hy.mono (by omega) (by omega)) (hg.mono (by omega) (by omega))
    (Nat.mul_pos (Nat.two_pow_pos _) (base_pos _ _ hd))

/-- A suffix for arbitrary signed inputs. The only arithmetic precondition
    is positivity of the incoming denominator. The empty old word means zero. -/
theorem advance_spec (hd : 0 < d) (ha : U v ρ s h (width (L*m) b) a d)
    (hz : ZVec v ρ s h (width (L*m) b) (L*m) zs z) (ho : ZVec v ρ s h w m os old) :
    Spec v s (advanceB m L b p w a zs os) (advanceN m L b p w) (fun r =>
      ZVec v ρ (s+advanceN m L b p w) (h+advanceD m L b p w) (outWidth m L b p w) m r
        (advance m L d (2^p) z old)) := by
  have hp : p+1 < temp m L b p w := by unfold temp scaleBits; omega
  rw [advanceB, advanceN, advanceD, ← Nat.add_assoc s, ← Nat.add_assoc h,
    ← Nat.add_assoc (s+_), ← Nat.add_assoc (h+_)]
  refine Spec.seq (denomB_spec (p := p) (w := w) ha) ?_
  intro den hden
  refine Spec.seq (unit_spec (ρ := ρ) (d := h+scaleD m L b p w) hp) ?_
  rintro g ⟨hg,hl⟩
  apply parZ
  intro j hj
  have hs := Nat.le_add_right (s+scaleN m L b p w+unitN (temp m L b p w)) (j*cellN m L b p w)
  exact cellB_spec hj hd (ha.mono (by omega) (by omega)) (hz.mono (by omega) (by omega))
    (ho.mono (by omega) (by omega)) (hden.mono (by omega) (by omega))
    (hg.mono hs (Nat.le_refl _)) (hl.mono hs (Nat.le_refl _))

/-- Pure rewiring, usable at any positive destination width. -/
def resizeB (W : Nat) (f : Build Lines) : Build Lines :=
  seqB f fun r => pureB (gridPorts W r)

@[simp] theorem resizeB_size (W : Nat) (f : Build Lines) (s : Nat) :
    (resizeB W f s).size = (f s).size := Nat.add_zero _

theorem resize_spec {f : Build Lines} {N H W R : Nat} {x : IVec}
    (hf : Spec v s f N (fun r => ZVec v ρ (s+N) H (2*W+1) m r x))
    (hR : 0 < R) (hfit : ∀ i, i < m → Signed R (x i)) :
    Spec v s (resizeB W f) N (fun r => ZVec v ρ (s+N) H R m r x) :=
  matrixAlias_spec hf fun _ h => gridPorts_spec h hR hfit

theorem advance_as {R : Nat} (hd : 0 < d) (ha : U v ρ s h (width (L*m) b) a d)
    (hz : ZVec v ρ s h (width (L*m) b) (L*m) zs z) (ho : ZVec v ρ s h w m os old)
    (hR : 0 < R) (hfit : ∀ i, i < m → Signed R (advance m L d (2^p) z old i)) :
    Spec v s (resizeB (temp m L b p w) (advanceB m L b p w a zs os)) (advanceN m L b p w)
      (fun r => ZVec v ρ (s+advanceN m L b p w) (h+advanceD m L b p w) R m r
        (advance m L d (2^p) z old)) :=
  resize_spec (advance_spec hd ha hz ho) hR hfit

#print axioms advanceB_size
#print axioms advanceB_out
#print axioms cellB_spec
#print axioms advance_spec
#print axioms advance_as

end CCV.MixedTail
