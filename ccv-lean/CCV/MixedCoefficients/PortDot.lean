import CCV.MixedCoefficients.PortGrid

namespace CCV.MixedCoefficients.Ports
open CCV.Sharing CCV.MixedClear CCV.MixedSeries CCV.MixedBridge CCV.SeriesDag

variable {v : Trace} {ρ : Env} {s d B b c n : Nat} {zero : Port}
  {a e : Fin n → Port} {x y : Fin n → Fraction} {r q : Spin.Z n}

private def factor (n : Nat) := fdiv (fnat n) (fsub (fnat n) fone)

private theorem factor_good (n : Nat) : Good (n+(n+0+1)) (factor n) (Spin.d n) := by
  rw [Spin.d_eq]
  exact (Good.nat n).div ((Good.nat n).sub (Good.one 0))

private theorem factor_eq (hn : 2 ≤ n) : factor n = ⟨n,n-1⟩ := by
  have h : (n : Int) - 1 > 0 := by omega
  have he : fsub (fnat n) fone = ⟨(n : Int) - 1,1⟩ := by
    simp [fsub, fadd, fnat, fneg, fone, Int.sub_eq_add_neg]
  have hi : finv ⟨(n : Int) - 1,1⟩ = ⟨1,n-1⟩ := by
    dsimp only [finv]
    rw [ite_eq_right (Int.ne_of_gt h), ite_eq_right (show ¬ (n : Int)-1 < 0 by omega),
      show ((n : Int)-1).natAbs = n-1 by omega, Int.natCast_one]
  rw [factor, he, fdiv, hi]
  simp [fmul, fnat]

/-- The two literals are the vector length and its predecessor. -/
def factorB (B n : Nat) := pairB (zlitB (B+2) n) (zlitB (B+2) ((n-1 : Nat) : Int))

private theorem factor_spec (hn : 2 ≤ n) (hw : n+(n+0+1) ≤ B) :
    Spec v s (factorB B n) ((B+2)+(B+2)) (fun o =>
      Entry v ρ (s+((B+2)+(B+2))) d B o (factor n)) := by
  have hf := (factor_good n).mono hw
  rw [factor_eq hn] at hf ⊢
  have hd : (((n-1 : Nat) : Int)).natAbs ≤ 2^B := by rw [Int.natAbs_natCast]; exact hf.small.2
  exact pair_spec (D := 0) (E := 0) (x := ⟨n,n-1⟩) hf.rep.1
    (zlit_spec (Nat.succ_pos _) (MixedDag.port_signed hf.small.1))
    (zlit_spec (Nat.succ_pos _) (MixedDag.port_signed hd))

def lanesB (B : Nat) (zero : Port) (a e : Fin n → Port) :=
  parB n (mulN B) fun i => if h : i < n then mulB B (a ⟨i,h⟩) (e ⟨i,h⟩) else pureB zero

private theorem lanes_spec (hw : b+c ≤ B) (hx : ∀ i, Good b (x i) (r i))
    (hy : ∀ i, Good c (y i) (q i)) (ha : ∀ i, Entry v ρ s d B (a i) (x i))
    (he : ∀ i, Entry v ρ s d B (e i) (y i)) :
    Spec v s (lanesB B zero a e) (n*mulN B) (fun u => ∀ i : Fin n,
      Entry v ρ (s+n*mulN B) (d+mulD B) B (u i.val) (fmul (x i) (y i))) := by
  let z := fun i => if h : i < n then fmul (x ⟨i,h⟩) (y ⟨i,h⟩) else fzero
  have h : Spec v s (lanesB B zero a e) (n*mulN B) (fun u => ∀ i, i < n →
      Entry v ρ (s+n*mulN B) (d+mulD B) B (u i) (z i)) := by
    apply Spec.par (fun i p => Entry v ρ (s+n*mulN B) (d+mulD B) B p (z i))
    intro i hi
    simp only [z, dite_eq_left hi]
    let j : Fin n := ⟨i,hi⟩
    have hs := Nat.le_add_right s (i*mulN B)
    apply (mul_spec ((ha j).mono hs (Nat.le_refl _)) ((he j).mono hs (Nat.le_refl _))
      ((hx j).mono (by omega : b ≤ B)).small ((hy j).mono (by omega : c ≤ B)).small
      (((hx j).mul (hy j)).mono hw).small).map
    exact fun _ h => h.mono (Mantissa.end_lane hi s _) (Nat.le_refl _)
  exact h.map fun u hu i => by simpa only [z, dite_eq_left i.isLt] using hu i.val i.isLt

def dotB (B : Nat) (zero : Port) (a e : Fin n → Port) :=
  seqB (factorB B n) fun f =>
  seqB (lanesB B zero a e) fun u =>
  seqB (sumB B n zero u) (mulB B f)

def dotN (B n : Nat) := (B+2+(B+2)) + (n*mulN B + (sumN B n + mulN B))
def dotD (B n : Nat) := mulD B + sumD B n + mulD B

@[simp] theorem dot_size (B : Nat) (zero : Port) (a e : Fin n → Port) (s : Nat) :
    (dotB B zero a e s).size = dotN B n := by
  simp only [dotB, seqB, factorB, pairB, zlitB, parB, pureB, lanesB, sum_size, mul_size,
    Nat.add_zero, Nat.mul_one, dotN]

/-- The width premise is an input bound, including the entire summation.
    No intermediate or output fit certificate is required. -/
theorem dot_spec (hn : 2 ≤ n) (hw : dotBits n b c ≤ B)
    (hx : ∀ i, Good b (x i) (r i)) (hy : ∀ i, Good c (y i) (q i))
    (hz : Entry v ρ s d B zero fzero) (ha : ∀ i, Entry v ρ s d B (a i) (x i))
    (he : ∀ i, Entry v ρ s d B (e i) (y i)) :
    Spec v s (dotB B zero a e) (dotN B n) (fun o =>
      Entry v ρ (s+dotN B n) (d+dotD B n) B o (fdot x y)) := by
  have hd : n+(n+0+1) ≤ B := by unfold dotBits at hw; omega
  have ht : (b+c+1)*n ≤ B := by unfold dotBits at hw; omega
  have hl : b+c ≤ B := Nat.le_trans (Nat.le_succ _)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < n)) ht)
  have hp (i : Fin n) := (hx i).mul (hy i)
  let L := B+2+(B+2)
  rw [dotN, dotD, ← Nat.add_assoc s, ← Nat.add_assoc (s+L),
    ← Nat.add_assoc (s+L+n*mulN B), ← Nat.add_assoc d, ← Nat.add_assoc d]
  refine Spec.seq (factor_spec (ρ := ρ) (d := d) hn hd) ?_
  intro f hf
  have hs := Nat.le_add_right s L
  refine Spec.seq (lanes_spec (zero := zero) hl hx hy
    (fun i => (ha i).mono hs (Nat.le_refl _)) (fun i => (he i).mono hs (Nat.le_refl _))) ?_
  intro u hu
  have hs' := Nat.le_add_right (s+L) (n*mulN B)
  refine Spec.seq (fsum_spec ht (fun i => (hp i).small)
    (hz.mono (Nat.le_trans hs hs') (Nat.le_add_right d (mulD B))) hu) ?_
  intro t ht'
  exact mul_spec (hf.mono (Nat.le_trans hs' (Nat.le_add_right _ _))
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) ht'
    ((factor_good n).mono hd).small ((good_sum hp).mono ht).small ((good_dot hx hy).mono hw).small

theorem dotN_poly {B n : Nat → Nat} (hb : Poly B) (hn : Poly n) :
    Poly (fun i => dotN (B i) (n i)) := by
  have hw := hb.add (Poly.const 2)
  have hm := mulN_poly hb
  exact (hw.add hw).add ((hn.mul hm).add ((sumN_poly hb hn).add hm))

theorem dotD_cubic {L : Nat} (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) (hn : n ≤ 2^L) :
    dotD B n ≤ 90 * L^3 := by
  have h1 := zdotD_quadratic (W := B+2) (n := 1) hl
    ((Series.rounds_spec _ _).mpr (by rw [show Series.rounds 1 = 0 by decide]; omega))
    (by rw [show Series.rounds 1 = 0 by decide]; omega)
  have h2 := Nat.pow_le_pow_right hl (by decide : 2 ≤ 3)
  have hs := sumD_cubic hl hw hn
  unfold dotD mulD
  omega

#print axioms dot_spec
#print axioms dotN_poly
#print axioms dotD_cubic

end CCV.MixedCoefficients.Ports
