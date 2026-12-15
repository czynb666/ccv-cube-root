import CCV.NoFanout.Distance
import CCV.Model.CheckingTable

namespace CCV.NoFanout

open CCV.Model

private theorem neg_dist (a b : Bool) :
    Plane.bitDist (!a) (!b) = Plane.bitDist a b := by
  cases a <;> cases b <;> rfl

private theorem cmp_bound (a b c d : Bool) :
    Plane.bitDist (a && b) (c && d) + Plane.bitDist (a || b) (c || d) ≤
      Plane.bitDist a c + Plane.bitDist b d := by
  revert a b c d
  decide

/-- A successful gate cannot increase the distance charged to its input
    occurrences, including the external bit of an input gate. -/
theorem gate_bound {N : Nat} {g : Gate N} {x y v w z z'}
    (h : g.eval x v = some z) (k : g.eval y w = some z') :
    outDist z z' ≤ refDist v w g + charge x y g := by
  cases g <;> simp only [Gate.eval] at h k
  case drop | copy =>
    obtain ⟨_, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_, hw, rfl⟩ := Option.map_eq_some_iff.mp k
    simp [outDist, refDist, Gate.refs, charge, hv, hw, cellDist]
  case pad | input | const | load =>
    cases h
    cases k
    simp [outDist, refDist, Gate.refs, charge, cellDist, Plane.bitDist]
  case' perm f p =>
    split at h <;> try contradiction
    rename_i ht
    rw [ite_eq_left ht] at k
    have hf := (atomTable_nodup_iff_injective f).mp ht
  case' pack i j p q =>
    split at h <;> try contradiction
    rename_i hij
    rw [ite_eq_left hij] at k
  all_goals
    split at h <;> try contradiction
    split at k <;> try contradiction
    cases h
    cases k
    simp [outDist, refDist, Gate.refs, charge, cellDist, *, neg_dist,
      Plane.dist_dual, Plane.dist_permute, Plane.dist_pack]
  · exact cmp_bound ..
  · exact Plane.meet_join_nonexpansive ..
  · exact Plane.split_nonexpansive ..

#print axioms gate_bound

end CCV.NoFanout
