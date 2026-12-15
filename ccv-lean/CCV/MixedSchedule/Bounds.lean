import CCV.MixedSchedule.BoundsShape

namespace CCV.MixedSchedule.Bounds

open Replay (sizeBits)
open Encoding.Extra.Mixed (Data)
open MixedInput (inputs)

variable {m P N L : Nat}

/-- The assignment is physically present as well as the record fields. -/
theorem external (hm : m ≤ L) (hp : P ≤ L) (hn : N ≤ L) :
    Budget P N L 2 ∧ Bound L 12 4 (inputs m P N) ∧
    sizeBits (inputs m P N) ≤ 4 * (sizeBits L + 3) := by
  obtain ⟨hs,hw⟩ := MixedInput.input_scale hm hp hn
  rw [Nat.mul_pow] at hs
  exact ⟨dimensions hp hn, hs, hw⟩

theorem joint (m P N : Nat) :
    Budget P N (m+P+N) 2 ∧ Bound (m+P+N) 12 4 (inputs m P N) := by
  obtain ⟨hs,hl,_⟩ := external (L := m+P+N) (m := m) (P := P) (N := N)
    (by omega) (by omega) (by omega)
  exact ⟨hs,hl⟩

theorem input_length (u : Data m P N) : (List.ofFn u.bits).length = inputs m P N :=
  List.length_ofFn

theorem input_lower (m P N : Nat) : m + (N+5)*P ≤ inputs m P N :=
  Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) m

/-- Each nonempty description pays for `P*N` fields whether or not it parses. -/
theorem nonempty (m N : Nat) (hp : 0 < P) :
    let L := inputs m P N
    m + P + N ≤ L ∧ coords P N ≤ 17*L ∧ Budget P N L 1 := by
  intro L
  have hl : m + (N+5)*P ≤ L := input_lower _ _ _
  rw [Nat.add_mul] at hl
  have hn : N ≤ N*P := Nat.le_mul_of_pos_right _ hp
  have hc : coords P N ≤ 17*L := by
    rw [coords, pad, Nat.max_eq_right (by omega : 1 ≤ 17*P), Nat.mul_assoc, Nat.mul_comm P N]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨by omega, hc, of_coords (by omega) (by omega) (by decide) (by decide) ?_⟩
  rw [Bound, Nat.pow_one]
  omega

theorem zero_records (m N : Nat) :
    inputs m 0 N = m ∧ pad 0 = 1 ∧ coords 0 N = N ∧ stages 0 = 4096 ∧
    Budget 0 N (m+N) 1 := by
  have hc : coords 0 N = N := Nat.one_mul _
  refine ⟨by simp [inputs], rfl, hc, rfl, of_coords (by omega) (by omega) (by decide) (by decide) ?_⟩
  rw [Bound, hc, Nat.pow_one]
  omega

/-- At zero records even a fixed assignment length allows arbitrarily many
    padded coordinates. A length-only bound would require bypassing the bank. -/
theorem zero_unbounded (m : Nat) (f : Nat → Nat) :
    ∃ N, 3 ≤ N ∧ f (inputs m 0 N) < coords 0 N ∧
      f (inputs m 0 N) < coords 0 N * width 0 N := by
  let N := f m + 3
  obtain ⟨hl,_,hc,_,_⟩ := zero_records m N
  have hw : N ≤ N * width 0 N := Nat.le_mul_of_pos_right _ (by unfold width; omega)
  refine ⟨N, ?_⟩
  rw [hl, hc]
  unfold N at *
  omega

/-- The empty instance can skip the bank entirely, retaining the atom check. -/
theorem zero_execute (u : Data m 0 N) :
    Encoding.Extra.Mixed.execute u = if 3 ≤ N then some Model.Store.empty else none := by
  split
  next hn =>
    apply Encoding.Extra.Mixed.execute_iff.mpr
    refine ⟨Fin.elim0, fun i => i.elim0, hn, ?_⟩
    rw [List.ofFn_zero]
    rfl
  next hn =>
    exact Encoding.Extra.Mixed.execute_none_iff.mpr
      (Encoding.Extra.Mixed.reject_iff.mpr (.inl (by omega)))

/-- A fixed-length bit string need not satisfy any syntactic or semantic test. -/
theorem at_length {xs : List Bool} (hl : xs.length = inputs m P N) :
    m ≤ xs.length ∧ P ≤ xs.length ∧
    Budget P N (if P = 0 then xs.length + N else xs.length) 1 := by
  rw [hl]
  refine ⟨Nat.le_add_right _ _, MixedInput.n_le _ _ _, ?_⟩
  split
  next he =>
    subst P
    rw [(zero_records m N).1]
    exact (zero_records m N).2.2.2.2
  next he => exact (nonempty m N (Nat.pos_of_ne_zero he)).2.2

theorem tape (u : Data m P N) :
    let L := (List.ofFn u.bits).length
    m ≤ L ∧ P ≤ L ∧ Budget P N (if P = 0 then L+N else L) 1 :=
  at_length (input_length u)

#print axioms external
#print axioms joint
#print axioms input_lower
#print axioms nonempty
#print axioms zero_records
#print axioms zero_unbounded
#print axioms zero_execute
#print axioms at_length
#print axioms tape

end CCV.MixedSchedule.Bounds
