import CCV.MixedCoefficients.Source
import CCV.MixedCoefficients.Routing
import CCV.MixedCoefficients.Kernel
import CCV.MixedCoefficients.Labels
import CCV.MixedCoefficients.Grid

namespace CCV.MixedCoefficients
open CCV.MixedTensor CCV.MixedSeries CCV.Spin CCV.Slots.Mix CCV.Sharing

structure FSlice where
  u : Fraction := fzero
  A : Nat → Fraction := fun _ => fzero
  Q : Nat → Nat → Fraction := fun _ _ => fzero

structure GoodSlice (b : Nat) (v : FSlice) (x : Slice) : Prop where
  u : Good b v.u x.u
  A : ∀ r, Good b (v.A r) (x.A r)
  Q : ∀ r s, Good b (v.Q r s) (x.Q r s)

variable {k : Nat}

def fparent (P t a : Nat) (f : FMat (k+1) → Fraction) :=
  fblock (k+1) (start P k t a) fun r => f (mbasis k r)

def fconvolution (P t a i : Nat) (f : FMat (k+1) → FMat (k+1) → Fraction) :=
  fpairs P k t a i fun r s => f (mbasis k r) (mbasis k s)

/-- Row decoder. The only numerical input read by an inverse row is its old parent. -/
def row (j : Nat) (Y : Nat → FMat (k+1)) (P t i c : Nat) : Option (Node (k+1)) → FSlice
  | none => {}
  | some (.src .high) => { u := mcoord (k := k) (mscalar (high j t)) c }
  | some (.src .low) => { u := mcoord (k := k) (mscalar (low j t)) c }
  | some (.un (.lin o) a) => { A := fparent P t a fun H => mcoord (mun o H) c }
  | some (.bin o a b) =>
    { A := fun r => fadd (fparent P t a (fun H => mcoord (mbin o H (mscalar fzero)) c) r)
                         (fparent P t b (fun V => mcoord (mbin o (mscalar fzero) V) c) r) }
  | some (.un .inv a) =>
    let p := Y a
    { A := fparent P t a fun H => mcoord (mkernel p H (minv p)) c
      Q := fconvolution P t a i fun H V => mcoord (mkernel p H V) c }

/-- `v` bounds each reconstructed coordinate; `h` bounds the stage index.
    Both binary contributions fit even if their blocks coincide. -/
def rowBits (k v h : Nat) :=
  let w := basisBits k
  let l := labelBits (k+1) w
  4*h + (l+l+1) + kernelBits (k+1) v w (invBits (k+1) v) + kernelBits (k+1) v w w

theorem rowBits_poly {k v h : Nat → Nat} (hk : Poly k) (hv : Poly v) (hh : Poly h) :
    Poly (fun i => rowBits (k i) (v i) (h i)) := by
  have hn := hk.add (Poly.const 1)
  have hw := basisBits_poly hk
  have hl := labelBits_poly hn hw
  have hs := ((Poly.const 4).mul hh).add ((hl.add hl).add (Poly.const 1))
  exact (hs.add (kernelBits_poly hn hv hw (invBits_poly hn hv))).add (kernelBits_poly hn hv hw hw)

variable {P i j h v t a b : Nat} {Y : Nat → FMat (k+1)} {y : Nat → Coordinates.Data k}

theorem good_parent {f : FMat (k+1) → Fraction} {x : Mat (k+1) → Rat}
    (hf : ∀ r, Good b (f (mbasis k r)) (x (basis k r))) (r : Nat) :
    Good b (fparent P t a f r) (parent P t a x r) := good_block hf r

theorem good_convolution {f : FMat (k+1) → FMat (k+1) → Fraction}
    {x : Mat (k+1) → Mat (k+1) → Rat} (hi : i < P)
    (hf : ∀ r s, Good b (f (mbasis k r) (mbasis k s)) (x (basis k r) (basis k s))) (r s : Nat) :
    Good b (fconvolution P t a i f r s) (convolution P t a i x r s) := good_pairs hi hf r s

theorem good_row (hn : 3 ≤ k+1) (hj : j ≤ h) (hi : i < P) (t c : Nat)
    (q : Option (Node (k+1)))
    (hold : ∀ a, q = some (.un .inv a) → MGood v (Y a) (Coordinates.decode (y a))) :
    GoodSlice (rowBits k v h) (row j Y P t i c q) (coefficients hn (scale j) y P t i c q) := by
  have hs : 4*j ≤ rowBits k v h := by dsimp only [rowBits]; omega
  have hz := Good.zero (rowBits k v h)
  cases q with
  | none => exact ⟨hz, fun _ => hz, fun _ _ => hz⟩
  | some q =>
    cases q with
    | src o =>
      cases o with
      | high => exact ⟨(MGood.scalar ((good_high j t).mono hs)).coord c, fun _ => hz, fun _ _ => hz⟩
      | low => exact ⟨(MGood.scalar ((good_low j t).mono hs)).coord c, fun _ => hz, fun _ _ => hz⟩
    | un o a =>
      cases o with
      | lin o =>
        refine ⟨hz, fun r => ?_, fun _ _ => hz⟩
        simp only [row, coefficients]
        apply good_parent
        exact fun s => ((good_un hn o (good_basis k s)).coord c).mono (by dsimp only [rowBits]; omega)
      | inv =>
        have hp := hold a rfl
        refine ⟨hz, fun r => ?_, fun r s => ?_⟩ <;> simp only [row, coefficients]
        · apply good_parent
          exact fun u => ((hp.kernel (good_basis k u) hp.inv).coord c).mono (by dsimp only [rowBits]; omega)
        · apply good_convolution hi
          exact fun u w => ((hp.kernel (good_basis k u) (good_basis k w)).coord c).mono
            (Nat.le_add_left _ _)
    | bin o a b =>
      have h0 := MGood.scalar (n := k+1) (Good.zero (basisBits k))
      refine ⟨hz, fun r => ?_, fun _ _ => hz⟩
      simp only [row, coefficients]
      let l := labelBits (k+1) (basisBits k)
      apply Good.mono (b := l+l+1) _ (by dsimp only [l, rowBits]; omega)
      apply Good.add (b := l) (c := l)
      · apply good_parent
        exact fun u => (good_bin hn o (good_basis k u) h0).coord c
      · apply good_parent
        exact fun u => (good_bin hn o h0 (good_basis k u)).coord c

#print axioms good_row
#print axioms rowBits_poly

end CCV.MixedCoefficients
