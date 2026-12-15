import CCV.MixedClear.Product

namespace CCV.MixedClear
open Sharing Series MixedSeries MixedBridge Words

/-- A group reads one linear denominator after the quadratic ones. The last
    group of a row reads only the source, with the same tree allocation. -/
private def groupB (n b : Nat) (p : System Port) (i j : Nat) : Build Bus :=
  let tree := prodB (width n b) (rounds (n+1)) (b+2)
  if j < n then tree (n+1) (fun k => if k < n then (p.Q i j k).den else (p.A i j).den)
  else tree 1 (fun _ => (p.u i).den)

def commonB (n b : Nat) (p : System Port) : Build Bus :=
  let W := width n b
  let t := rounds (n+1)
  let C := prodN W t
  let row := fun i => seqB (parB (n+1) C (groupB n b p i)) (prodB W t W (n+1))
  seqB (parB n ((n+1)*C+C) row) (prodB W t W n)

def commonN (n b : Nat) :=
  let C := prodN (width n b) (rounds (n+1))
  n*((n+1)*C+C)+C

def commonD (n b : Nat) :=
  let D := prodD (width n b) (rounds (n+1))
  D+D+D

@[simp] theorem common_size (n b : Nat) (p : System Port) (s : Nat) :
    (commonB n b p s).size = commonN n b := by
  simp only [commonB, seqB, parB, prod_size, commonN]

variable {v : Trace} {ρ : Env} {s d n b i : Nat} {p : System Port} {R : System Fraction}

/-- At both joins, the positive total bounds every factor, even though
    the incoming buses already have the full working width. -/
private theorem parallel_spec {k t W N D : Nat} {f : Nat → Build Bus} {g : Nat → Nat}
    (hk : k ≤ 2^t) (hpos : 0 < natProd k g) (hfit : natProd k g < 2^W)
    (hf : ∀ i, i < k → g i < 2^W → Spec v (s+i*N) (f i) N
      (fun r => U v ρ (s+i*N+N) (d+D) W r (g i))) :
    Spec v s (seqB (parB k N f) (prodB W t W k)) (k*N+prodN W t)
      (fun r => U v ρ (s+(k*N+prodN W t)) (d+(D+prodD W t)) W r (natProd k g)) := by
  rw [← Nat.add_assoc s, ← Nat.add_assoc d]
  refine Spec.seq (Spec.par (fun i r => U v ρ (s+k*N) (d+D) W r (g i)) ?_) ?_
  · intro j hj
    have hle := Nat.le_of_dvd hpos (prod_factor g hj)
    exact (hf j hj (Nat.lt_of_le_of_lt hle hfit)).map fun _ hu =>
      hu.mono (Mantissa.end_lane hj s N) (Nat.le_refl _)
  · exact fun _ h => prod_spec t h hk (Nat.le_refl W) hfit

private theorem prod_last (n : Nat) (f : Nat → Nat) (a : Nat) :
    natProd (n+1) (fun j => if j < n then f j else a) = a * natProd n f := by
  have h (m : Nat) (hm : m ≤ n) : natProd m (fun j => if j < n then f j else a) = natProd m f := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [natProd_succ, natProd_succ, ih (Nat.le_of_lt hm), ite_eq_left (show m < n from hm)]
  rw [natProd_succ, h n (Nat.le_refl _), ite_eq_right (Nat.lt_irrefl _), Nat.mul_comm]

private def groupDen (n : Nat) (R : System Fraction) (i j : Nat) :=
  if j < n then (R.A i j).den * natProd n (fun k => (R.Q i j k).den) else (R.u i).den

private theorem groups_eq (n : Nat) (R : System Fraction) (i : Nat) :
    natProd (n+1) (groupDen n R i) = rowDen n R i :=
  prod_last n (fun j => (R.A i j).den * natProd n (fun k => (R.Q i j k).den)) (R.u i).den

private theorem group_spec (h : Inputs v ρ s d n b p R) (hi : i < n) (j : Nat)
    (hfit : groupDen n R i j < 2^width n b) :
    Spec v s (groupB n b p i j) (prodN (width n b) (rounds (n+1))) (fun r =>
      U v ρ (s+prodN (width n b) (rounds (n+1))) (d+prodD (width n b) (rounds (n+1)))
        (width n b) r (groupDen n R i j)) := by
  by_cases hj : j < n
  · simp only [groupB, groupDen, ite_eq_left hj] at hfit ⊢
    rw [← prod_last n (fun k => (R.Q i j k).den) (R.A i j).den] at hfit ⊢
    refine prod_spec (rounds (n+1)) ?_ (rounds_cover _) (input_le_width n b) hfit
    intro k _
    by_cases hk : k < n
    · simpa only [ite_eq_left hk] using (h.Q i hi j hj k hk).den
    · simpa only [ite_eq_right hk] using (h.A i hi j hj).den
  · simp only [groupB, groupDen, ite_eq_right hj] at hfit ⊢
    have hu : natProd 1 (fun _ => (R.u i).den) = (R.u i).den := by rw [natProd_const, Nat.pow_one]
    rw [← hu] at hfit ⊢
    exact prod_spec (rounds (n+1)) (f := fun _ => (p.u i).den) (g := fun _ => (R.u i).den)
      (fun _ _ => (h.u i hi).den) (Nat.two_pow_pos _) (input_le_width n b) hfit

theorem common_spec (hr : SmallInput n b R) (h : Inputs v ρ s d n b p R) :
    Spec v s (commonB n b p) (commonN n b) (fun r =>
      U v ρ (s+commonN n b) (d+commonD n b) (width n b) r (common n R)) := by
  have hrow (i : Nat) (hi : i < n) : 0 < rowDen n R i := by
    refine Nat.mul_pos (h.u i hi).pos (prod_pos fun j hj => ?_)
    exact Nat.mul_pos (h.A i hi j hj).pos (prod_pos fun k hk => (h.Q i hi j hj k hk).pos)
  have hfit : common n R < 2^width n b := by
    apply Nat.lt_of_le_of_lt (common_bound hr)
    exact Nat.pow_lt_pow_right (by decide) (by have := den_le_bits n b; unfold width; omega)
  dsimp only [commonB, commonN, commonD, common]
  refine parallel_spec (Nat.le_trans (Nat.le_succ n) (rounds_cover _)) (prod_pos hrow) hfit ?_
  intro i hi hiFit
  have hiPos := hrow i hi
  rw [← groups_eq] at hiPos hiFit ⊢
  refine parallel_spec (rounds_cover (n+1)) hiPos hiFit ?_
  intro j _ hjFit
  exact group_spec (h.mono (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    (Nat.le_refl d)) hi j hjFit

#print axioms common_size
#print axioms common_spec

end CCV.MixedClear
