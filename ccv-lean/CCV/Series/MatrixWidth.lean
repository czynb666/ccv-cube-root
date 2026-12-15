import CCV.Series.Width

namespace CCV.Series

variable {m B d p r e i j : Nat} {g : Nat → Row} {q : Seq} {A D : Mat} {P S : IMat}

theorem weight_fits (hw : Weights m g q) (hq : Quantized B m g q) (hi : i < m)
    {a b : Nat} (h : g i = .avg a b) :
    Signed (width B m) (weightCodes B q i) ∧ Signed (width B m) (radix B - weightCodes B q i) := by
  have hp : B ≤ frac B m := by
    simpa only [Nat.pow_zero, Nat.one_mul] using
      block_le (Nat.zero_le (rounds m)) (Nat.zero_lt_of_lt hi) B
  obtain ⟨h0,h1⟩ := hw i hi a b h
  have hg := hq i hi a b h
  have hd := (grid_one B).encode_sub hg
  rw [encode_one] at hd
  unfold weightCodes
  rw [← hd]
  exact ⟨hg.signed hp (Nat.zero_le _) (by rw [Rat.pow_zero]; grind),
    ((grid_one _).sub hg).signed hp (Nat.zero_le _) (by rw [Rat.pow_zero]; grind)⟩

theorem idbl_fits (ht : Topo m g) (hw : Weights m g q) (hq : Quantized B m g q)
    (hd : d ≤ rounds m) (hi : i < m) (hj : j < m) :
    let U := idbl B m (imat B g (weightCodes B q)) d
    Signed (width B m) (U.1 i j) ∧ Signed (width B m) (U.2 i j) := by
  obtain ⟨hp,hs⟩ := idbl_exact hq d
  obtain ⟨gp,gs⟩ := dbl_grid hq d
  obtain ⟨bp,bs⟩ := dbl_norm ht hw d
  have h := block_le hd (Nat.zero_lt_of_lt hi) B
  dsimp only
  rw [hp i hi j hj, hs i hi j hj]
  exact ⟨(gp i hi j hj).signed h (Nat.zero_le _) (by rw [Rat.pow_zero]; exact bp.entry hi hj),
    (gs i hi j hj).signed h (by unfold expo; exact Nat.le_trans hd (Nat.le_add_right _ _))
      (bs.entry hi hj)⟩

theorem imm_fits (ga : MatGrid m p A) (gb : MatGrid m r D) (hp : Stores m p P A)
    (hs : Stores m r S D) (ha : RowBound m A 1) (hb : RowBound m D ((2:Rat)^e))
    (hf : p+r ≤ frac B m) (he : e ≤ expo B m) (hi : i < m) (hj : j < m) :
    SumFits (width B m) m (fun k => P i k * S k j) := by
  apply sum_fits_of_bound (f := fun k => A i k * D k j) hf he
  · exact fun k hk => (ga i hi k hk).mul (gb k hk j hj)
  · intro k hk
    rw [hp i hi k hk, hs k hk j hj, (ga i hi k hk).encode_mul (gb k hk j hj)]
  · simpa only [Rat.one_mul] using mm_abs_sum_bound ha hb hi hj

theorem idbl_step_fits (ht : Topo m g) (hw : Weights m g q) (hq : Quantized B m g q)
    (hd : d < rounds m) (hi : i < m) (hj : j < m) :
    let U := idbl B m (imat B g (weightCodes B q)) d
    SumFits (width B m) m (fun k => U.1 i k * U.1 k j) ∧
    SumFits (width B m) m (fun k => U.1 i k * U.2 k j) ∧
    Signed (width B m) (U.2 i j * radix (2^d*B)) ∧
    Signed (width B m) (U.2 i j * radix (2^d*B) + imm m U.1 U.2 i j) := by
  obtain ⟨hp,hs⟩ := idbl_exact hq d
  obtain ⟨gp,gs⟩ := dbl_grid hq d
  obtain ⟨bp,bs⟩ := dbl_norm ht hw d
  have h := block_le (d := d+1) hd (Nat.zero_lt_of_lt hi) B
  rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul] at h
  have he : d ≤ expo B m := by unfold expo; omega
  refine ⟨imm_fits gp gp hp hp bp (e := 0) (by rw [Rat.pow_zero]; exact bp) h
    (Nat.zero_le _) hi hj, imm_fits gp gs hp hs bp bs h he hi hj, ?_,
    (idbl_fits ht hw hq (d := d+1) hd hi hj).2⟩
  have hg := gs i hi j hj
  rw [hs i hi j hj, ← hg.align]
  exact (hg.mono (Nat.le_add_left _ _)).signed h he (bs.entry hi hj)

#print axioms weight_fits
#print axioms idbl_fits
#print axioms idbl_step_fits

end CCV.Series
