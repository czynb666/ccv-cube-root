import CCV.MixedCoefficients.Ports
import CCV.MixedCoefficients.ArithmeticProducts
import CCV.SeriesDag.Depth

namespace CCV.MixedCoefficients.Ports
open CCV.Sharing CCV.MixedClear CCV.MixedSeries CCV.MixedBridge CCV.SeriesDag
open CCV.Series (rounds rounds_cover)

/-- Same postorder layout as `Sharing.wordTreeB`, with pairs of buses and
    one shared `0/1` pad. Neither child reads a gate of the other. -/
def treeB (B : Nat) (zero : Port) : Nat → Nat → (Nat → Port) → Build Port
  | 0, n, a => pureB (if n = 0 then zero else a 0)
  | t+1, n, a =>
    let l := min n (2^t)
    seqB (treeB B zero t l a) fun x =>
    seqB (treeB B zero t (n-l) (fun i => a (l+i))) fun y =>
    plusB B x y

def sumB (B n : Nat) (zero : Port) (a : Nat → Port) := treeB B zero (rounds n) n a
def sumN (B n : Nat) := wordTreeN (rounds n) (plusN B)
def sumD (B n : Nat) := rounds n * plusD B

@[simp] theorem tree_size (B : Nat) (zero : Port) (t n : Nat) (a : Nat → Port) (s : Nat) :
    (treeB B zero t n a s).size = wordTreeN t (plusN B) := by
  induction t generalizing s n a with
  | zero => simp [treeB, pureB, wordTreeN]
  | succ t ih => rw [treeB, wordTreeN_succ]; simp only [seqB, ih, plus_size]

@[simp] theorem sum_size (B n : Nat) (zero : Port) (a : Nat → Port) (s : Nat) :
    (sumB B n zero a s).size = sumN B n := tree_size ..

variable {v : Trace} {ρ : Env} {s d B b t n : Nat} {zero : Port}
  {a : Nat → Port} {f : Nat → Fraction}

private theorem tree_short (hn : n ≤ 2^t) (hw : (b+1)*n ≤ B)
    (hf : ∀ i, i < n → ShortEntry b (f i)) : ShortEntry B (ftree t n f) := by
  rw [ftree_eq_frs hn, ShortEntry, frs_num, frs_den]
  rw [Nat.add_mul, Nat.one_mul] at hw
  exact ⟨Nat.le_trans (MixedDag.SmallVec.isum_bound (crossTerms_bound hf))
           (Nat.pow_le_pow_right (by decide) (by omega)),
         Nat.le_trans (prod_bound fun i hi => (hf i hi).2)
           (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem tree_spec (hn : n ≤ 2^t) (hw : (b+1)*n ≤ B) (hf : ∀ i, i < n → ShortEntry b (f i))
    (hz : Entry v ρ s d B zero fzero) (ha : ∀ i, i < n → Entry v ρ s d B (a i) (f i)) :
    Spec v s (treeB B zero t n a) (wordTreeN t (plusN B)) (fun r =>
      Entry v ρ (s+wordTreeN t (plusN B)) (d+t*plusD B) B r (ftree t n f)) := by
  induction t generalizing s n a f with
  | zero =>
    simp only [treeB, ftree, wordTreeN, Nat.pow_zero, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    apply Spec.pure
    split
    · exact hz
    · exact ha 0 (by omega)
  | succ t ih =>
    have ho := tree_short hn hw hf
    rw [ftree] at ho
    rw [Nat.pow_succ] at hn
    let l := min n (2^t)
    have hln : l ≤ n := Nat.min_le_left _ _
    have hl : l ≤ 2^t := Nat.min_le_right _ _
    have hr : n-l ≤ 2^t := by unfold l; omega
    have hwl := Nat.le_trans (Nat.mul_le_mul_left (b+1) hln) hw
    have hwr := Nat.le_trans (Nat.mul_le_mul_left (b+1) (Nat.sub_le n l)) hw
    have hfl := fun i (hi : i < l) => hf i (Nat.lt_of_lt_of_le hi hln)
    have hfr := fun i (_ : i < n-l) => hf (l+i) (by omega)
    rw [treeB, ftree, wordTreeN_succ, Nat.succ_mul t, ← Nat.add_assoc d,
      ← Nat.add_assoc s, ← Nat.add_assoc (s + wordTreeN t (plusN B))]
    refine Spec.seq (ih hl hwl hfl hz (fun i hi => ha i (Nat.lt_of_lt_of_le hi hln))) ?_
    intro x hx
    have hs := Nat.le_add_right s (wordTreeN t (plusN B))
    refine Spec.seq (ih (a := fun i => a (l+i)) (f := fun i => f (l+i)) hr hwr hfr
      (hz.mono hs (Nat.le_refl _)) (fun i hi => (ha (l+i) (by omega)).mono hs (Nat.le_refl _))) ?_
    intro y hy
    exact plus_spec (hx.mono (Nat.le_add_right _ _) (Nat.le_refl _)) hy
      (tree_short hl hwl hfl) (tree_short hr hwr hfr) ho

theorem sum_spec (hw : (b+1)*n ≤ B) (hf : ∀ i, i < n → ShortEntry b (f i))
    (hz : Entry v ρ s d B zero fzero) (ha : ∀ i, i < n → Entry v ρ s d B (a i) (f i)) :
    Spec v s (sumB B n zero a) (sumN B n) (fun r =>
      Entry v ρ (s+sumN B n) (d+sumD B n) B r (frs n f)) := by
  rw [← ftree_eq_frs (rounds_cover n)]
  exact tree_spec (rounds_cover n) hw hf hz ha

theorem fsum_spec {g : Fin n → Fraction} (hw : (b+1)*n ≤ B)
    (hf : ∀ i, ShortEntry b (g i)) (hz : Entry v ρ s d B zero fzero)
    (ha : ∀ i : Fin n, Entry v ρ s d B (a i.val) (g i)) :
    Spec v s (sumB B n zero a) (sumN B n) (fun r =>
      Entry v ρ (s+sumN B n) (d+sumD B n) B r (fsum g)) := by
  let f := fun i => if h : i < n then g ⟨i,h⟩ else fzero
  rw [fsum_eq_frs g f (fun i => by simp [f])]
  apply sum_spec hw _ hz
  · intro i hi; simpa only [f, dite_eq_left hi] using ha ⟨i,hi⟩
  · intro i hi; simpa only [f, dite_eq_left hi] using hf ⟨i,hi⟩

theorem mulN_poly {B : Nat → Nat} (h : Poly B) : Poly (fun i => mulN (B i)) := by
  have hm := zdotN_poly (h.add (Poly.const 2)) (Poly.const 1)
  exact hm.add hm

theorem plusN_poly {B : Nat → Nat} (h : Poly B) : Poly (fun i => plusN (B i)) := by
  have hw := h.add (Poly.const 2)
  exact (zdotN_poly hw (Poly.const 2)).add (zdotN_poly hw (Poly.const 1))

theorem sumN_poly {B n : Nat → Nat} (hb : Poly B) (hn : Poly n) :
    Poly (fun i => sumN (B i) (n i)) := (plusN_poly hb).tree (rounds_short hn)

theorem sumD_cubic {L : Nat} (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) (hn : n ≤ 2^L) :
    sumD B n ≤ 30 * L^3 := by
  have h1 := zdotD_quadratic (W := B+2) (n := 1) hl
    ((Series.rounds_spec _ _).mpr (by rw [show rounds 1 = 0 by decide]; omega)) (by
      rw [show rounds 1 = 0 by decide]; omega)
  have h2 := zdotD_quadratic (W := B+2) (n := 2) hl
    ((Series.rounds_spec _ _).mpr (by rw [show rounds 2 = 1 by decide]; exact hw)) (by
      rw [show rounds 2 = 1 by decide]; omega)
  have he : plusD B ≤ 30*L^2 := by unfold plusD; omega
  rw [sumD, show L^3 = L * L^2 from Nat.pow_succ', Nat.mul_left_comm 30]
  exact Nat.mul_le_mul ((Series.rounds_spec _ _).mpr hn) he

#print axioms sum_spec
#print axioms fsum_spec
#print axioms sumN_poly
#print axioms sumD_cubic

end CCV.MixedCoefficients.Ports
