import CCV.Picks.Address
import CCV.Encoding.Codec

namespace CCV.Picks

open CCV.Model CCV.Encoding

variable {m : Nat}

theorem time_complete {d : Nat} (hd : d < m * m) : ∃ t j : Fin m, d = time t j := by
  have hm : 0 < m := by
    cases m with
    | zero => simp at hd
    | succ => omega
  refine ⟨⟨d / m, (Nat.div_lt_iff_lt_mul hm).mpr hd⟩, ⟨d % m, Nat.mod_lt d hm⟩, ?_⟩
  change d = d / m * m + d % m
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem program_input (r : Fin m → Ranking m) {i : Nat} (hi : i < m + m) :
    (program r)[i]? = some (.input i) := by
  rw [program, Named.compile, List.getElem?_append_left (by simp [hi]),
    List.getElem?_eq_getElem (by simp [hi]), List.getElem_map, List.getElem_ofFn]

theorem program_inputs_lt (r : Fin m → Ranking m) {a : Nat} (h : .input a ∈ program r) :
    a < m + m := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  by_cases hl : i < m + m
  · rw [program_input r hl] at hi
    cases hi
    exact hl
  obtain ⟨hb, _⟩ := List.getElem?_eq_some_iff.mp hi
  rw [(program_stats r).1] at hb
  obtain ⟨t, j, ht⟩ := time_complete (m := m) (d := i - (m + m)) (by omega)
  rw [show i = m + m + time t j by omega, program_position, comparison] at hi
  cases Option.some.inj hi

/-- Each record stores a three-bit tag and two fields of this width. -/
def fieldWidth (m : Nat) : Nat := (m + 2).log2 + 1 + ((m + 2).log2 + 1) + 1

theorem field_capacity (m : Nat) : 2 * (m + m + m * m) ≤ 2 ^ fieldWidth m := by
  have h : m + 2 ≤ 2 ^ ((m + 2).log2 + 1) := Nat.le_of_lt Nat.lt_log2_self
  have hsq : m + m + m * m ≤ (m + 2) * (m + 2) := by
    rw [Nat.add_mul, Nat.mul_add]
    omega
  rw [fieldWidth, Nat.pow_succ, Nat.pow_add, Nat.mul_comm 2]
  exact Nat.mul_le_mul_right 2 (Nat.le_trans hsq (Nat.mul_le_mul h h))

theorem program_fits (r : Fin m → Ranking m) : Fits (fieldWidth m) (program r) := by
  have hw := field_capacity m
  refine fits_iff.mpr ⟨fun _ => Nat.succ_pos _, ?_, ?_⟩
  · intro a ha
    have := program_inputs_lt r ha
    omega
  · intro g hg p hp
    obtain ⟨s, hr⟩ := program_runs r
    obtain ⟨ht, hu, _, hv⟩ := bRun_linear hr
    have hused : p ∈ s.used := by
      rw [hu]
      exact List.mem_flatMap.mpr ⟨g, hg, hp⟩
    obtain ⟨b, hb⟩ := hv.usedOut p hused
    have hlt := hv.bound p b hb
    rw [ht, (program_stats r).1] at hlt
    exact Nat.lt_of_lt_of_le hlt hw

def description (r : Fin m → Ranking m) : List Bool :=
  (encodeBits (fieldWidth m) (program r)).get (by
    obtain ⟨_, h⟩ := encodeBits_exists_iff.mpr (program_fits r)
    simp [h])

theorem description_eq (r : Fin m → Ranking m) :
    encodeBits (fieldWidth m) (program r) = some (description r) := (Option.some_get _).symm

theorem description_decode (r : Fin m → Ranking m) :
    decodeBits (fieldWidth m) (m + m + m * m) (description r) = some (program r) :=
  decodeBits_eq_some_iff.mpr ⟨(program_stats r).1, description_eq r⟩

theorem description_lookup (r : Fin m → Ranking m) (t j : Fin m) :
    readRow (fieldWidth m) (m + m + time t j) (codeInput (description r)) =
      encodeRow (.cmp (leftIn t j) (rightIn r t ((r t).item j))) := by
  rw [codeInput_encodeBits (description_eq r)]
  have he := program_lookup r t j
  exact readRow_encodeNet he (program_fits r _ (List.mem_iff_getElem?.mpr ⟨_, he⟩))

theorem description_length (r : Fin m → Ranking m) :
    (description r).length = (m + m + m * m) * (9 + 4 * (m + 2).log2) := by
  rw [encodeBits_length (description_eq r), (program_stats r).1]
  congr 1
  unfold stride fieldWidth
  omega

theorem description_bound (r : Fin m → Ranking m) :
    (description r).length ≤ 39 * (m * m) * (m + 2).log2 := by
  have hm : m ≤ m * m := by
    cases m with
    | zero => exact Nat.le_refl 0
    | succ m => rw [Nat.succ_mul]; omega
  have hl : 1 ≤ (m + 2).log2 := (Nat.le_log2 (by omega)).mpr (by change 2 ≤ m + 2; omega)
  rw [description_length]
  calc
    _ ≤ 3 * (m * m) * (13 * (m + 2).log2) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by rw [← Nat.mul_assoc, Nat.mul_right_comm 3 (m * m) 13]

#print axioms program_fits
#print axioms description_decode
#print axioms description_lookup
#print axioms description_length
#print axioms description_bound

end CCV.Picks
