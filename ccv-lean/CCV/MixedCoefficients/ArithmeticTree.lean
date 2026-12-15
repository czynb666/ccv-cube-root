import CCV.MixedCoefficients.Arithmetic

namespace CCV.MixedCoefficients
open MixedSeries Words

variable {n d b : Nat}

theorem fadd_zero (a : Fraction) : fadd a fzero = a := by
  cases a; simp [fadd, fzero]

theorem fadd_comm (a b : Fraction) : fadd a b = fadd b a := by
  simp only [fadd, Fraction.mk.injEq]
  exact ⟨Int.add_comm .., Nat.mul_comm ..⟩

theorem fzero_add (a : Fraction) : fadd fzero a = a := by
  rw [fadd_comm, fadd_zero]

/-- Literal associativity, including the unreduced numerator and denominator. -/
theorem fadd_assoc (a b c : Fraction) : fadd (fadd a b) c = fadd a (fadd b c) := by
  simp only [fadd, Fraction.mk.injEq, Int.natCast_mul, Nat.mul_assoc]
  grind

theorem frs_den (n : Nat) (f : Nat → Fraction) :
    (frs n f).den = natProd n (fun i => (f i).den) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [frs, natProd_succ]; exact congrArg (· * (f n).den) ih

theorem frs_split (a b : Nat) (f : Nat → Fraction) :
    frs (a+b) f = fadd (frs a f) (frs b (fun i => f (a+i))) := by
  induction b with
  | zero => rw [Nat.add_zero, frs, fadd_zero]
  | succ b ih => rw [Nat.add_succ, frs, ih, frs, fadd_assoc]

theorem frs_head (n : Nat) (f : Nat → Fraction) :
    frs (n+1) f = fadd (f 0) (frs n (fun i => f (i+1))) := by
  rw [Nat.add_comm n 1, frs_split, frs, frs, fzero_add]
  simp only [Nat.add_comm 1]

theorem fsum_eq_frs (f : Fin n → Fraction) (g : Nat → Fraction)
    (h : ∀ i : Fin n, f i = g i.val) : fsum f = frs n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have e : fsum f = fadd (f 0) (fsum (fun i : Fin n => f i.succ)) := by
      unfold fsum
      rw [List.finRange_succ, fsumOn]
      congr 1
      induction List.finRange n with
      | nil => rfl
      | cons i is ih => rw [List.map_cons, fsumOn, fsumOn, ih]
    rw [e, h, frs_head, ih _ (fun i => g (i+1)) (fun i => h i.succ)]
    rfl

theorem fsum_den (f : Fin n → Fraction) (g : Nat → Fraction)
    (h : ∀ i : Fin n, f i = g i.val) :
    (fsum f).den = natProd n (fun i => (g i).den) := by
  rw [fsum_eq_frs f g h, frs_den]

/-- Same split and neutral padding as `Sharing.wordTreeB`. -/
def ftree : Nat → Nat → (Nat → Fraction) → Fraction
  | 0, n, f => if n = 0 then fzero else f 0
  | d+1, n, f =>
    let l := min n (2^d)
    fadd (ftree d l f) (ftree d (n-l) (fun i => f (l+i)))

theorem ftree_eq_frs (hn : n ≤ 2^d) (f : Nat → Fraction) : ftree d n f = frs n f := by
  induction d generalizing n f with
  | zero =>
    rw [Nat.pow_zero] at hn
    rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
    · rfl
    · simp [ftree, frs, fzero_add]
  | succ d ih =>
    rw [Nat.pow_succ] at hn
    let l := min n (2^d)
    have hl : l ≤ 2^d := Nat.min_le_right _ _
    have hr : n-l ≤ 2^d := by unfold l; omega
    have hs := frs_split l (n-l) f
    rw [Nat.add_sub_of_le (show l ≤ n from Nat.min_le_left _ _)] at hs
    rw [ftree, ih hl, ih hr, hs]

theorem ftree_eq_fsum (hn : n ≤ 2^d) (f : Fin n → Fraction) (g : Nat → Fraction)
    (h : ∀ i : Fin n, f i = g i.val) : ftree d n g = fsum f := by
  rw [ftree_eq_frs hn, fsum_eq_frs f g h]

theorem good_ftree {f : Nat → Fraction} {x : Nat → Rat} (hn : n ≤ 2^d)
    (h : ∀ i, i < n → Good b (f i) (x i)) :
    Good ((b+1)*n) (ftree d n f) (Series.rs n x) := by
  rw [ftree_eq_frs hn]
  exact good_rs h

#print axioms fadd_assoc
#print axioms frs_den
#print axioms fsum_den
#print axioms ftree_eq_frs
#print axioms ftree_eq_fsum
#print axioms good_ftree

end CCV.MixedCoefficients
