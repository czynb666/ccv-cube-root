import CCV.MixedClear.Base

namespace CCV.MixedClear
open Sharing SeriesDag MixedSeries MixedBridge

def arraysN (n N : Nat) := n*N + (n*(n*N) + n*(n*(n*N)))

/-- The three blocks occupy consecutive addresses, but no block uses another's outputs. -/
def arraysB (n m N : Nat) (L : Lane) (z : Bus) (p : System Port) : Build (System Bus) :=
  seqB (parB n N fun i => L i 0 z (p.u i)) fun u =>
  seqB (parB n (n*N) fun i => parB n N fun j => L i (weight m j) z (p.A i j)) fun A =>
  seqB (parB n (n*(n*N)) fun i => parB n (n*N) fun j => parB n N fun k =>
    L i (weight m j + weight m k) z (p.Q i j k)) fun Q =>
  pureB ⟨u,A,Q⟩

@[simp] theorem arrays_size (n m N : Nat) (L : Lane) (z : Bus) (p : System Port) (s : Nat) :
    (arraysB n m N L z p s).size = arraysN n N := rfl

variable {v : Trace} {ρ : Env} {s d n m b N D : Nat} {L : Lane} {z : Bus}
  {p : System Port} {R : System Fraction}

theorem arrays_spec (hL : LaneSpec m n b L N D) (h : SmallInput n b R)
    (hp : Inputs v ρ s d n b p R) (hz : U v ρ s d (width n b) z (common n R)) :
    Spec v s (arraysB n m N L z p) (arraysN n N) (fun r =>
      MixedDag.ZSystem v ρ (s+arraysN n N) (d+D) (width n b) n r (integer m n R)) := by
  let E := s+arraysN n N
  let P := Z v ρ E (d+D) (width n b)
  let F := integer m n R
  have cell {i t l : Nat} {a : Fraction} {x : Port} (hi : i < n) (ha : ShortEntry b a)
      (hx : Entry v ρ s d b x a) (hl : s ≤ l) (he : l+N ≤ E) :
      Spec v l (L i t z x) N (fun y => P y (MixedSeries.clear (common n R) (weight m i) t a)) := by
    apply (hL (t := t) hi ha (common_bound h) (hz.mono hl (Nat.le_refl d))
      (hx.mono hl (Nat.le_refl d))).map
    exact fun _ hy => hy.mono he (Nat.le_refl _)
  have eu : s+n*N ≤ E := by unfold E arraysN; omega
  have eA : s+n*N+n*(n*N) ≤ E := by unfold E arraysN; omega
  have eQ : s+n*N+n*(n*N)+n*(n*(n*N)) ≤ E := by unfold E arraysN; omega
  unfold arraysB arraysN
  refine Spec.seq (Spec.par (fun i x => P x (F.u i)) ?_) ?_
  · intro i hi
    exact cell hi (h.source i hi) (hp.u i hi) (Nat.le_add_right _ _)
      (Nat.le_trans (Mantissa.end_lane hi _ _) eu)
  intro u hu
  refine Spec.seq (Spec.par (fun i (row : Nat → Bus) => ∀ j, j < n → P (row j) (F.A i j)) ?_) ?_
  · intro i hi
    apply Spec.par (fun j x => P x (F.A i j))
    intro j hj
    have ei := Nat.le_trans (Mantissa.end_lane hi _ _) eA
    exact cell hi (h.linear i hi j hj) (hp.A i hi j hj) (by omega)
      (Nat.le_trans (Mantissa.end_lane hj _ _) ei)
  intro A hA
  refine matrixAlias_spec (Spec.par (fun i (mat : Matrix) =>
    ∀ j, j < n → ∀ k, k < n → P (mat j k) (F.Q i j k)) ?_) ?_
  · intro i hi
    apply Spec.par (fun j (row : Nat → Bus) => ∀ k, k < n → P (row k) (F.Q i j k))
    intro j hj
    apply Spec.par (fun k x => P x (F.Q i j k))
    intro k hk
    have ei := Nat.le_trans (Mantissa.end_lane hi _ _) eQ
    have ej := Nat.le_trans (Mantissa.end_lane hj _ _) ei
    exact cell hi (h.quad i hi j hj k hk) (hp.Q i hi j hj k hk) (by omega)
      (Nat.le_trans (Mantissa.end_lane hk _ _) ej)
  · exact fun _ hQ => ⟨hu,hA,hQ⟩

#print axioms arrays_size
#print axioms arrays_spec

end CCV.MixedClear
