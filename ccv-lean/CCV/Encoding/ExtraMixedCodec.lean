import CCV.Encoding.ExtraMixed

namespace CCV.Encoding.Extra.Mixed

open Model

variable {m n N : Nat} {d : Rows n N}

def Covered (m : Nat) (d : Rows n N) := ∀ i, Bounded m n (d i)

/-- All internal addresses fit by the model's linear execution theorem. -/
theorem covered_of_typed (hx : ∀ i, InputOK m (d i)) (hw : WellTyped (List.ofFn d)) :
    Covered m d := by
  obtain ⟨s, hs⟩ := (wellTyped_iff_run (fun _ => false) _).mp hw
  obtain ⟨ht, hu, _, hv⟩ := run_linear hs
  rw [List.length_ofFn] at ht
  refine fun i => ⟨hx i, fun p hp => ?_⟩
  have used : p ∈ s.used := by
    rw [hu]
    exact List.mem_flatMap.mpr ⟨d i, List.mem_ofFn.mpr ⟨i, rfl⟩, hp⟩
  obtain ⟨v, he⟩ := hv.usedOut p used
  exact ht ▸ hv.bound p v he

def column (d : Rows n N) (z : Nat) : Nat :=
  if h : z / (N+5) < n then (code (d ⟨_, h⟩)).entry (z % (N+5)) else 0

theorem column_at (d : Rows n N) (i : Fin n) {j : Nat} (hj : j < N+5) :
    column d (j + (N+5)*i.val) = (code (d i)).entry j := by
  rw [column, Nat.add_mul_div_left _ _ (by omega : 0 < N+5), Nat.div_eq_of_lt hj,
    Nat.zero_add, dite_eq_left i.isLt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- Encoding only requires bounded indices. Semantic faults can still be encoded. -/
def encode (x : Fin m → Bool) (d : Rows n N) (_h : Covered m d) : Data m n N :=
  pack (size m n N) ((N+5)*n) x (column d)

theorem reads_encode (x : Fin m → Bool) (h : Covered m d) : Reads (encode x d h) d := by
  intro i
  refine ⟨Record.read_eq ?_, (h i).1⟩
  intro j hj
  have hb := Nat.mul_le_mul_left (N+5) i.isLt
  rw [Nat.mul_succ] at hb
  have hi : j + (N+5)*i.val < (N+5)*n := by omega
  have fit : column d (j + (N+5)*i.val) < 2 ^ size m n N := by
    rw [column_at d i hj]
    exact entry_fits (h i) j
  exact (field_pack x _ hi fit).trans (column_at d i hj)

theorem decode_encode (x : Fin m → Bool) (h : Covered m d) :
    decode (encode x d h) = if 3 ≤ N ∧ WellTyped (List.ofFn d) then some d else none := by
  have hr := reads_encode x h
  rw [decode, dite_eq_left hr.complete, (reads_build _ hr.complete).unique hr]

theorem capacity_iff (m : Nat) (d : Rows n N) :
    (∃ b : Data m n N, decode b = some d) ↔
    (∀ i, InputOK m (d i)) ∧ 3 ≤ N ∧ WellTyped (List.ofFn d) := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨hr, hg⟩ := decode_iff.mp hb
    exact ⟨fun i => (hr i).2, hg⟩
  · rintro ⟨hx, hN, hw⟩
    have h := covered_of_typed hx hw
    exact ⟨encode (fun _ => false) d h, by rw [decode_encode, ite_eq_left ⟨hN, hw⟩]⟩

/-- Equality even on malformed networks: both sides reject a static fault. -/
theorem execute_encode (x : Fin m → Bool) (h : Covered m d) (hN : 3 ≤ N) :
    execute (encode x d h) = run (extend x) (List.ofFn d) := by
  rw [execute, decode_encode]
  by_cases hw : WellTyped (List.ofFn d)
  · rw [ite_eq_left ⟨hN, hw⟩, Option.bind_some, encode, input_pack]
  · rw [ite_eq_right (fun he => hw he.2)]
    exact ((reject_iff_run_none (extend x) _).mp ((Model.reject_iff _).mpr hw)).symm

#print axioms covered_of_typed
#print axioms reads_encode
#print axioms decode_encode
#print axioms capacity_iff
#print axioms execute_encode

end CCV.Encoding.Extra.Mixed
