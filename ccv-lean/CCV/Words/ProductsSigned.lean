import CCV.Words.Gates

namespace CCV.Words

variable {h t n w u d k : Nat} {x y : Word} {plus : Word → Word → Word}

/-- Extend the sign by wiring; the empty word represents zero. -/
def signPad (w : Nat) (x : Word) : Word := fun i =>
  if w = 0 then .lit false else x (min i (w - 1))

theorem shallow_signPad (u : Nat) (hx : Shallow w x d) : Shallow u (signPad w x) d := by
  intro i _
  unfold signPad
  split
  · exact Nat.zero_le _
  · exact hx _ (by omega)

private theorem val_signPad_low (ρ : Nat → Bool) (hu : u ≤ w) (x : Word) :
    val ρ u (signPad w x) = val ρ u x := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [val, val, ih (by omega)]
    simp [signPad, show w ≠ 0 by omega, Nat.min_eq_left (show u ≤ w - 1 by omega)]

theorem sval_signPad (ρ : Nat → Bool) (hw : w ≤ u) (x : Word) :
    sval ρ u (signPad w x) = sval ρ w x := by
  induction hw with
  | refl =>
    cases w with
    | zero => rfl
    | succ w =>
      rw [sval, sval, val_signPad_low ρ (Nat.le_succ w)]
      simp [signPad]
  | @step u hu ih =>
    change w ≤ u at hu
    rw [← ih]
    cases u with
    | zero =>
      have : w = 0 := by omega
      simp [sval, val, signPad, this, Expr.eval]
    | succ u =>
      have he : signPad w x (u + 1) = signPad w x u := by
        simp only [signPad, Nat.min_eq_right (show w - 1 ≤ u + 1 by omega),
          Nat.min_eq_right (show w - 1 ≤ u by omega)]
      rw [sval, sval, val, he, Nat.pow_succ]
      cases (signPad w x u).eval ρ <;> simp <;> omega

private theorem sum_reduced (n M : Nat) (f : Nat → Nat) :
    natSum n (fun i => f i % M) % M = natSum n f % M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natSum_succ, natSum_succ, Nat.add_mod, ih, Nat.mod_mod, ← Nat.add_mod]

/-- Only the low `w` outputs are built: even the row adders need just `w` bits. -/
theorem val_mulWord_mod (ρ : Nat → Bool) (ha : AddsAt plus w) (hw : w ≤ 2 ^ h) (x y : Word) :
    val ρ w (mulWord plus h w x y) = val ρ w x * val ρ w y % 2 ^ w := by
  rw [mulWord, val_sumTree ρ ha hw]
  have hr (i : Nat) := Wire.narrow ρ (shiftedPartial w i x y) (show w ≤ 2 * w by omega)
  simp only [hr]
  rw [sum_reduced, sum_shiftedPartial ρ x y (Nat.le_refl w)]

theorem shallow_mulWord_mod (ha : AddDepthAt plus w k) (hx : Shallow w x d)
    (hy : Shallow w y d) : Shallow w (mulWord plus h w x y) (d + 1 + h * k) :=
  shallow_sumTree ha (fun _ hi j hj => shallow_shiftedPartial hi hx hy j (by omega))

private theorem sval_mod (ρ : Nat → Bool) (w : Nat) (x : Word) :
    sval ρ w x % ((2 ^ w : Nat) : Int) = (val ρ w x : Int) := by
  have hm : (val ρ w x : Int) % ((2 ^ w : Nat) : Int) = val ρ w x :=
    Int.emod_eq_of_lt (by omega) (by have := val_lt ρ w x; omega)
  rcases val_eq_sval ρ w x with he | he
  · rwa [← he]
  · rw [he, Int.add_emod_right] at hm
    exact hm.trans he.symm

private theorem sval_recover (ρ : Nat → Bool) {z : Int} (hf : FitsSigned w z)
    (he : (val ρ w x : Int) = z % ((2 ^ w : Nat) : Int)) : sval ρ w x = z := by
  have hs := sval_fits ρ w x
  have hm : (sval ρ w x + signedBias w) % ((2 ^ w : Nat) : Int) =
      (z + signedBias w) % ((2 ^ w : Nat) : Int) := by
    rw [Int.add_emod, Int.add_emod z, sval_mod, he]
  rw [Int.emod_eq_of_lt hs.1 hs.2, Int.emod_eq_of_lt hf.1 hf.2] at hm
  omega

theorem fitsSigned_mul {a b : Int} (hx : FitsSigned w a) (hy : FitsSigned w b) :
    FitsSigned (2 * w) (a * b) := by
  cases w with
  | zero =>
    simp [FitsSigned, signedBias] at hx hy ⊢
    have : a = 0 := by omega
    simp [this]
  | succ w =>
    rw [fitsSigned_succ] at hx hy
    rw [show 2 * (w + 1) = w + w + 1 + 1 by omega, fitsSigned_succ, Nat.pow_succ, Nat.pow_add]
    have hm := Nat.mul_le_mul (show a.natAbs ≤ 2 ^ w by omega) (show b.natAbs ≤ 2 ^ w by omega)
    rw [← Int.natAbs_mul] at hm
    have hp := Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w)
    omega

/-- Sign-extend the operands, then compute only the double-width residue. -/
def sMulWord (h w : Nat) (x y : Word) : Word :=
  mulWord (add h) h (2 * w) (signPad w x) (signPad w y)

theorem sval_sMulWord (ρ : Nat → Bool) (hw : 2 * w ≤ 2 ^ h) (x y : Word) :
    sval ρ (2 * w) (sMulWord h w x y) = sval ρ w x * sval ρ w y := by
  apply sval_recover ρ (fitsSigned_mul (sval_fits ρ w x) (sval_fits ρ w y))
  have hpad : w ≤ 2 * w := by omega
  rw [sMulWord, val_mulWord_mod ρ (Bits.adds hw) hw, Int.natCast_emod, Int.natCast_mul,
    Int.mul_emod (sval ρ w x), ← sval_signPad ρ hpad x, ← sval_signPad ρ hpad y,
    sval_mod, sval_mod]

theorem shallow_sMulWord (hw : 2 * w ≤ 2 ^ h) (hx : Shallow w x d) (hy : Shallow w y d) :
    Shallow (2 * w) (sMulWord h w x y) (d + 1 + h * (2 * h + 4)) :=
  shallow_mulWord_mod (Bits.addsDepth hw) (shallow_signPad _ hx) (shallow_signPad _ hy)

def intSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => intSum n f + f n

private theorem intSum_split (a b : Nat) (f : Nat → Int) :
    intSum (a + b) f = intSum a f + intSum b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [intSum]
  | succ b ih => rw [Nat.add_succ, intSum, ih, intSum, Int.add_assoc]

private theorem fitsSigned_add_bit {a b : Int} (ha : FitsSigned w a) (hb : FitsSigned w b) :
    FitsSigned (w + 1) (a + b) := by
  rw [fitsSigned_succ]
  cases w with
  | zero => simp [FitsSigned, signedBias] at ha hb ⊢; omega
  | succ w =>
    rw [fitsSigned_succ] at ha hb
    rw [Nat.pow_succ]
    omega

theorem fitsSigned_intSum {f : Nat → Int} (hn : n ≤ 2 ^ t)
    (hf : ∀ i, i < n → FitsSigned w (f i)) : FitsSigned (w + t) (intSum n f) := by
  induction t generalizing n f with
  | zero =>
    rw [Nat.pow_zero] at hn
    rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
    · cases w with
      | zero => simp [FitsSigned, signedBias, intSum]
      | succ w =>
        rw [Nat.add_zero, fitsSigned_succ, intSum]
        have := Nat.two_pow_pos w
        omega
    · simpa [intSum] using hf 0 (by decide)
  | succ t ih =>
    rw [Nat.pow_succ] at hn
    let l := min n (2 ^ t)
    have hl : l ≤ n := Nat.min_le_left _ _
    have ha := ih (n := l) (f := f) (Nat.min_le_right _ _) (fun i hi => hf i (by omega))
    have hb := ih (n := n - l) (f := fun i => f (l + i)) (by unfold l; omega)
      (fun i hi => hf _ (by omega))
    have hs := fitsSigned_add_bit ha hb
    rw [← intSum_split, Nat.add_sub_of_le hl] at hs
    exact hs

theorem sval_sumTree_exact (ρ : Nat → Bool) (ha : AddsAt plus w) (hn : n ≤ 2 ^ t)
    (f : Nat → Word) (hf : FitsSigned w (intSum n (fun i => sval ρ w (f i)))) :
    sval ρ w (sumTree plus t n f) = intSum n (fun i => sval ρ w (f i)) := by
  apply sval_recover ρ hf
  rw [val_sumTree ρ ha hn, Int.natCast_emod]
  clear hf hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have hm : (val ρ w (f n) : Int) % ((2 ^ w : Nat) : Int) = val ρ w (f n) :=
      Int.emod_eq_of_lt (by omega) (by have := val_lt ρ w (f n); omega)
    rw [natSum_succ, intSum, Int.natCast_add, Int.add_emod, ih, hm,
      Int.add_emod (intSum n _), sval_mod]

def sSumWide (plus : Word → Word → Word) (t w n : Nat) (f : Nat → Word) : Word :=
  sumTree plus t n (fun i => signPad w (f i))

theorem sval_sSumWide (ρ : Nat → Bool) (ha : AddsAt plus (w + t)) (hn : n ≤ 2 ^ t)
    (f : Nat → Word) :
    sval ρ (w + t) (sSumWide plus t w n f) = intSum n (fun i => sval ρ w (f i)) := by
  rw [sSumWide, sval_sumTree_exact ρ ha hn]
  · simp only [sval_signPad ρ (Nat.le_add_right w t)]
  · simp only [sval_signPad ρ (Nat.le_add_right w t)]
    exact fitsSigned_intSum hn (fun i _ => sval_fits ρ w (f i))

theorem shallow_sSumWide {f : Nat → Word} (ha : AddDepthAt plus (w + t) k)
    (hf : ∀ i, i < n → Shallow w (f i) d) :
    Shallow (w + t) (sSumWide plus t w n f) (d + t * k) :=
  shallow_sumTree ha (fun i hi => shallow_signPad _ (hf i hi))

def sDotWord (h t w n : Nat) (x y : Nat → Word) : Word :=
  sSumWide (add h) t (2 * w) n (fun i => sMulWord h w (x i) (y i))

theorem sval_sDotWord (ρ : Nat → Bool) (hw : 2 * w + t ≤ 2 ^ h) (hn : n ≤ 2 ^ t)
    (x y : Nat → Word) :
    sval ρ (2 * w + t) (sDotWord h t w n x y) =
      intSum n (fun i => sval ρ w (x i) * sval ρ w (y i)) := by
  rw [sDotWord, sval_sSumWide ρ (Bits.adds hw) hn]
  simp only [sval_sMulWord ρ (show 2 * w ≤ 2 ^ h by omega)]

theorem shallow_sDotWord {x y : Nat → Word} (hw : 2 * w + t ≤ 2 ^ h)
    (hx : ∀ i, i < n → Shallow w (x i) d) (hy : ∀ i, i < n → Shallow w (y i) d) :
    Shallow (2 * w + t) (sDotWord h t w n x y) (d + 1 + h * (2 * h + 4) + t * (2 * h + 4)) :=
  shallow_sSumWide (Bits.addsDepth hw)
    (fun i hi => shallow_sMulWord (by omega) (hx i hi) (hy i hi))

#print axioms sval_sMulWord
#print axioms shallow_sMulWord
#print axioms sval_sSumWide
#print axioms shallow_sSumWide
#print axioms sval_sDotWord
#print axioms shallow_sDotWord

end CCV.Words
