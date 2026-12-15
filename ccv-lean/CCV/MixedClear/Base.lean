import CCV.MixedBridge.Width
import CCV.Sharing.TreeWide

namespace CCV.MixedClear
open Sharing Series SeriesDag MixedSeries MixedBridge

/-- The two fields are addresses, not values or literals. -/
structure Port where
  num : Bus
  den : Bus

abbrev U := Mantissa.Number

structure Entry (v : Trace) (ρ : Env) (s d b : Nat) (p : Port) (a : Fraction) : Prop where
  num : Z v ρ s d (b+2) p.num a.num
  den : U v ρ s d (b+2) p.den a.den
  pos : 0 < a.den

structure Inputs (v : Trace) (ρ : Env) (s d n b : Nat) (p : System Port) (R : System Fraction) : Prop where
  u : ∀ i, i < n → Entry v ρ s d b (p.u i) (R.u i)
  A : ∀ i, i < n → ∀ j, j < n → Entry v ρ s d b (p.A i j) (R.A i j)
  Q : ∀ i, i < n → ∀ j, j < n → ∀ k, k < n → Entry v ρ s d b (p.Q i j k) (R.Q i j k)

def width (n b : Nat) := bits n b + 2

variable {v : Trace} {ρ : Env} {s d s' d' n b : Nat}

theorem Entry.mono {p : Port} {q : Fraction} (h : Entry v ρ s d b p q)
    (hs : s ≤ s') (hd : d ≤ d') : Entry v ρ s' d' b p q :=
  ⟨h.num.mono hs hd,h.den.mono hs hd,h.pos⟩

theorem Inputs.mono {p : System Port} {R : System Fraction} (h : Inputs v ρ s d n b p R)
    (hs : s ≤ s') (hd : d ≤ d') : Inputs v ρ s' d' n b p R where
  u i hi := (h.u i hi).mono hs hd
  A i hi j hj := (h.A i hi j hj).mono hs hd
  Q i hi j hj k hk := (h.Q i hi j hj k hk).mono hs hd

theorem coef_le_bits (n b : Nat) : coefBits n b ≤ bits n b := by
  unfold bits MixedBridge.budget
  exact Nat.le_trans (show coefBits n b ≤ slope n (coefBits n b) by unfold slope; omega)
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem input_le_width (n b : Nat) : b+2 ≤ width n b := by
  have h := coef_le_bits n b
  unfold coefBits at h
  unfold width
  omega

theorem den_le_bits (n b : Nat) : denBits n b ≤ bits n b := by
  have h := coef_le_bits n b
  unfold coefBits at h
  omega

def prodB (W t w k : Nat) (f : Nat → Bus) : Build Bus :=
  prodWideB (rounds (2*W)) (rounds (2*W)) t W w k f

def prodN (W t : Nat) := prodWideN (rounds (2*W)) (rounds (2*W)) t W
def prodD (W t : Nat) := prodWideD (rounds (2*W)) (rounds (2*W)) t

@[simp] theorem prod_size (W t w k : Nat) (f : Nat → Bus) (s : Nat) :
    (prodB W t w k f s).size = prodN W t := prodWideB_size ..

/-- A lane is parameterized by the row and the weight of the parents. -/
abbrev Lane := Nat → Nat → Bus → Port → Build Bus

def LaneSpec (m n b : Nat) (L : Lane) (N D : Nat) : Prop :=
  ∀ {v : Trace} {ρ : Env} {s d i t c : Nat} {z : Bus} {p : Port} {a : Fraction},
    i < n → ShortEntry b a → c ≤ 2^denBits n b → U v ρ s d (width n b) z c →
    Entry v ρ s d b p a → Spec v s (L i t z p) N (fun r =>
      Z v ρ (s+N) (d+D) (width n b) r (MixedSeries.clear c (weight m i) t a))

end CCV.MixedClear
