import CCV.MixedInput.Front
import CCV.MixedInput.Tape
import CCV.MixedInput.Checks

namespace CCV.MixedInput
open Model Encoding.Extra.Mixed

/-- One fixed DAG for each triple of dimensions, including zero. Its only
    inputs are the explicit assignment and the consecutive record fields. -/
theorem fixed_family (m n N : Nat) :
    let C := circuit m n N
    let L := m + size m n N * ((N+5)*n)
    C.inputs = L ∧ C.size = L + cost m n N ∧ C.size ≤ (256*(L+2))^68 ∧
    (∀ i, i < C.size → C.depth i ≤ 1152 * Replay.sizeBits L ^ 2 ∧
      query m n N (encodedId m n N i) = C.gate i) ∧
    (∀ i, i < bands n → ∀ j, j < pitch n → pin m n N i j < C.size) ∧
    flag m n N < C.size ∧
    (∀ xs : List Bool, (xs.length = L ∧ C.eval xs (flag m n N) = true) ↔ ∃ d, parseBits m n N xs = some d) ∧
    (∀ b : Data m n N, ok b = true ↔ 3 ≤ N ∧ ∃ d, Reads b d ∧ (check (List.ofFn d)).isSome = true) := by
  obtain ⟨hin, hsz, hb, hd⟩ := resources m n N
  exact ⟨hin, hsz, hb, fun i hi => ⟨(hd i hi).1, query_eq hi⟩,
    fun _ hi _ hj => pin_lt m N hi hj, flag_lt m n N, flag_bits m n N, flag_check⟩

theorem parameter_bounds {m n N P : Nat} (hm : m ≤ P) (hn : n ≤ P) (ha : N ≤ P) :
    let C := circuit m n N
    C.size ≤ (256*(8*(P+2))^4)^68 ∧
      ∀ i, i < C.size → C.depth i ≤ 1152 * (4*(Replay.sizeBits P + 3))^2 := by
  obtain ⟨hl, hw⟩ := input_scale hm hn ha
  obtain ⟨_, _, hs, hd⟩ := resources m n N
  exact ⟨Nat.le_trans hs (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hl) _),
    fun i hi => Nat.le_trans (hd i hi).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _))⟩

/-- All routed fields of an accepted input, with no independently supplied
    syntax, port table, assignment, or successful run. -/
theorem layout (b : Data m n N) (ha : ok b = true) :
    let gs := List.ofFn (records b)
    let y := output b
    let a := Lift.Mixed.net b.input gs
    (check gs).isSome = true ∧ static b = check gs ∧
    readKind n y = (kindsOf gs).out ∧ readPort n y = a.ports.out ∧
    feeAt n y n = gs.countP Lift.Mixed.fee ∧ startAt n y n = a.rows.length ∧
    (∀ i : Fin n, loadAt n y i = source b.input (records b i) ∧
      startAt n y i = (Lift.Mixed.net b.input (gs.take i)).rows.length ∧
      ∀ u, u < 2 → operand n y i u = (records b i).refs[u]?.bind a.ports.out) ∧
    assembled b = a.rows ∧ (∀ i, (chunk b i).length ≤ 17) ∧
    ∃ s, execute b = some s ∧ ∀ p, p < 2*n → output b p 2 = (s.out p).isSome ∧
      (output b (lane n p) 0 = true ↔ p ∈ s.used) ∧ (output b (lane n p) 3 = true ↔ s.Live p) := by
  obtain ⟨h, hn, hw⟩ := accepted ha
  obtain ⟨s, he⟩ := (wellTyped_iff_run b.input _).mp hw
  refine ⟨(wellTyped_iff_check _).mp hw, static_eq h hn, readKind_eq h hw, readPort_eq h hw,
    (totals h).1, (totals h).2, fun i => ⟨loadAt_eq h i, startAt_eq h (Nat.le_of_lt i.isLt),
      fun _ hu => operand_eq h hw i hu⟩, assembled_eq h hw, chunk_bound b, s,
    execute_iff.mpr ⟨_, h, hn, he⟩, ?_⟩
  intro p hp
  rw [(run_linear he).2.1]
  refine ⟨?_, used_iff h hp, live_iff h he hp⟩
  rw [presence h ((wellTyped_rows _).mp hw).2.1 hp, Lift.Mixed.static_kinds he, Option.isSome_map]

#print axioms fixed_family
#print axioms parameter_bounds
#print axioms layout
#print axioms static_execute
#print axioms front_spec
#print axioms numPin_safe
#print axioms chunk_at
#print axioms boot_at
#print axioms interpret_solve
#print axioms interpret_eq
#print axioms evaluate_iff
#print axioms evaluate_flag
#print axioms generator_iff
#print axioms replay_pin

end CCV.MixedInput
