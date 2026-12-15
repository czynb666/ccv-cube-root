import CCV.MixedDag.Base

namespace CCV.MixedDag
open Series MixedSeries

variable {n p q W : Nat} {x y : IVec} {A B : IMat}

private theorem signed_of_small {z : Int} (hz : z.natAbs ≤ 2^p) (hw : p+2 ≤ W) :
    Signed W z := by
  have : 2^p < 2^(W-1) := Nat.pow_lt_pow_right (by decide) (by omega)
  unfold Signed radix
  omega

private theorem add_bound {s t : Int} (hs : s.natAbs ≤ 2^p) (ht : t.natAbs ≤ 2^q)
    (hp : p ≤ q) : (s+t).natAbs ≤ 2^(q+1) := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  rw [Nat.pow_succ]
  omega

theorem SmallVec.mul (hx : SmallVec n p x) (hy : SmallVec n q y) :
    SmallVec n (p+q) (fun i => x i * y i) := by
  intro i hi
  rw [Int.natAbs_mul, Nat.pow_add]
  exact Nat.mul_le_mul (hx i hi) (hy i hi)

theorem SmallVec.isum_bound (hx : SmallVec n p x) : (isum n x).natAbs ≤ 2^(n+p) := by
  have h : (isum n x).natAbs ≤ n*2^p := by
    induction n with
    | zero => simp [isum]
    | succ n ih =>
      have := ih (fun i hi => hx i (Nat.lt_succ_of_lt hi))
      have := hx n (Nat.lt_succ_self n)
      rw [isum, Nat.succ_mul]
      omega
  rw [Nat.pow_add]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self))

theorem SmallVec.sumFits (hx : SmallVec n p x) (hw : n+p+2 ≤ W) : SumFits W n x := by
  intro b
  refine signed_of_small (SmallVec.isum_bound ?_) hw
  intro i hi
  dsimp only
  split
  · exact hx i hi
  · exact Nat.zero_le _

def SmallMat (n p : Nat) (A : IMat) : Prop := ∀ i, i < n → SmallVec n p (A i)

theorem SmallMat.col (ha : SmallMat n p A) {j : Nat} (hj : j < n) :
    SmallVec n p (fun i => A i j) := fun i hi => ha i hi j hj

theorem SmallMat.mm (ha : SmallMat n p A) (hb : SmallMat n q B) :
    SmallMat n (n+(p+q)) (imm n A B) := fun i hi _ hj =>
  ((ha i hi).mul (hb.col hj)).isum_bound

/-- Each doubling pays n bits for an inner product and one for adding the old sum. -/
def idblExp (n p r : Nat) := 2^r * (p+n+1) - (n+1)

theorem idblExp_zero (n p : Nat) : idblExp n p 0 = p := by
  rw [idblExp, Nat.pow_zero, Nat.one_mul]
  omega

theorem idblExp_succ (n p r : Nat) :
    idblExp n p (r+1) = n + (idblExp n p r + idblExp n p r) + 1 := by
  have := Nat.le_mul_of_pos_left (p+n+1) (Nat.two_pow_pos r)
  unfold idblExp
  rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
  omega

theorem idblExp_mono {r s : Nat} (h : r ≤ s) : idblExp n p r ≤ idblExp n p s := by
  have := Nat.mul_le_mul_right (p+n+1) (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  unfold idblExp
  omega

/-- Both the power and the geometric sum are bounded without any triangularity hypothesis. -/
theorem idbl_bound (ha : SmallMat n p A) (r : Nat) :
    let U := idbl 0 n A r
    SmallMat n (idblExp n p r) U.1 ∧ SmallMat n (idblExp n p r) U.2 := by
  induction r with
  | zero =>
    simp only [idbl, idblExp_zero]
    refine ⟨ha, ?_⟩
    intro i _ j _
    unfold mark
    split
    · exact Nat.two_pow_pos p
    · exact Nat.zero_le _
  | succ r ih =>
    obtain ⟨hp,hs⟩ := ih
    simp only [idbl, Nat.mul_zero, idblExp_succ]
    constructor
    · intro i hi j hj
      exact Nat.le_trans (hp.mm hp i hi j hj) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    · intro i hi j hj
      simp only [show radix 0 = 1 from rfl, Int.mul_one]
      exact add_bound (hs i hi j hj) (hp.mm hs i hi j hj) (by omega)

theorem idbl_lin_fits (ha : SmallMat n p A) (hu : SmallVec n q y)
    (hw : n + (idblExp n p (rounds n) + q) + 2 ≤ W) : LinFits W n A y := by
  constructor
  · exact signed_of_small (p := 0) (by decide) (by omega)
  · intro r hr i hi j hj
    obtain ⟨hp,hs⟩ := idbl_bound ha r
    have hn : idblExp n p (r+1) + 2 ≤ W := by
      have := idblExp_mono (n := n) (p := p) (r := r+1) hr
      omega
    have hprod := hn
    rw [idblExp_succ] at hprod
    refine ⟨((hp i hi).mul (hp.col hj)).sumFits (by omega),
      ((hp i hi).mul (hs.col hj)).sumFits (by omega), ?_, ?_⟩
    · rw [show radix 0 = 1 from rfl, Int.mul_one]
      exact signed_of_small (hs i hi j hj) (by omega)
    · have h := (idbl_bound ha (r+1)).2 i hi j hj
      simp only [idbl, Nat.mul_zero] at h
      exact signed_of_small h hn
  · intro i hi
    exact (((idbl_bound ha (rounds n)).2 i hi).mul hu).sumFits hw

theorem SmallSystem.directed_bound {H i j : Nat} {F : MixedSeries.System Int}
    (hf : SmallSystem n H F) (m : Nat) (hi : i < n) (hj : j < n) :
    SmallVec n (H+1) (directed m F i j) := by
  intro k hk
  unfold directed
  refine add_bound (p := H) (q := H) ?_ ?_ (Nat.le_refl _)
  · split
    · exact hf.Q i hi j hj k hk
    · exact Nat.zero_le _
  · split
    · exact hf.Q i hi k hk j hj
    · exact Nat.zero_le _

theorem SmallSystem.matrix_bound {H : Nat} {F : MixedSeries.System Int}
    (hf : SmallSystem n H F) (hx : SmallVec n H x) (m : Nat) :
    SmallMat n (n+(H+1+H)+1) (matrix m n F x) := by
  intro i hi j hj
  exact add_bound (hf.A i hi j hj) ((hf.directed_bound m hi hj).mul hx).isum_bound (by omega)

theorem pass_fits {m n H : Nat} {F : MixedSeries.System Int} {x : Series.IVec}
    (hf : SmallSystem n H F) (hx : SmallVec n H x) :
    FormFits (workWidth n H) m n F x ∧
    LinFits (workWidth n H) n (MixedSeries.matrix m n F x) F.u := by
  have ha := hf.matrix_bound hx m
  have hw : n+(H+1+H)+1+2 ≤ workWidth n H := by
    have := Nat.le_mul_of_pos_left (2*H+2*n+4) (Nat.two_pow_pos (rounds n))
    unfold workWidth
    omega
  refine ⟨⟨?_, ?_, ?_⟩, idbl_lin_fits ha hf.u ?_⟩
  · intro i hi j hj k hk
    exact signed_of_small (hf.directed_bound m hi hj k hk) (by omega)
  · intro i hi j hj
    exact ((hf.directed_bound m hi hj).mul hx).sumFits (by omega)
  · exact fun i hi j hj => signed_of_small (ha i hi j hj) hw
  · have := Nat.mul_le_mul_left (2^rounds n)
      (show n+(H+1+H)+1+n+1 ≤ 2*H+2*n+4 by omega)
    unfold idblExp workWidth
    omega

#print axioms SmallVec.sumFits
#print axioms idbl_bound
#print axioms idbl_lin_fits
#print axioms SmallSystem.matrix_bound
#print axioms pass_fits

end CCV.MixedDag
