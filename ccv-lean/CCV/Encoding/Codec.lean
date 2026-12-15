import CCV.Encoding.CodecBits
import CCV.Encoding.CodecCapacity

namespace CCV.Encoding

open Model

variable {w n : Nat} {gs : List BGate} {bs : List Bool}

/-- A finite string with zero-extension for the random-access interface. -/
def codeInput (bs : List Bool) (k : Nat) : Bool := bs[k]?.getD false

/-- Checked encoding never silently replaces an out-of-range index by its low bits. -/
def encodeBits (w : Nat) (gs : List BGate) : Option (List Bool) :=
  if Fits w gs then
    some (List.ofFn fun k : Fin (gs.length * stride w) => encodeNet w gs k.val)
  else none

/-- Both missing bits and extra bits invalidate a finite description. -/
def decodeBits (w n : Nat) (bs : List Bool) : Option (List BGate) :=
  if bs.length = n * stride w then decodeNet w n (codeInput bs) else none

theorem encodeBits_eq_none_iff : encodeBits w gs = none ↔ ¬ Fits w gs := by
  unfold encodeBits
  split <;> simp_all

theorem encodeBits_exists_iff : (∃ bs, encodeBits w gs = some bs) ↔ Fits w gs := by
  unfold encodeBits
  split <;> simp_all

theorem encodeBits_length (h : encodeBits w gs = some bs) :
    bs.length = gs.length * stride w := by
  unfold encodeBits at h
  split at h
  · cases Option.some.inj h
    simp
  · contradiction

theorem decodeBits_eq_none_iff : decodeBits w n bs = none ↔
    bs.length ≠ n * stride w ∨ ∃ i, i < n ∧ (readRow w i (codeInput bs)).Malformed := by
  unfold decodeBits
  split <;> simp_all [decodeNet_eq_none_iff]

/-- The finite decoder accepts precisely the checked encoder's image, without
any additional well-formedness assumptions on its input. -/
theorem decodeBits_eq_some_iff : decodeBits w n bs = some gs ↔
    gs.length = n ∧ encodeBits w gs = some bs := by
  constructor
  · intro h
    unfold decodeBits at h
    split at h
    · rename_i len
      obtain ⟨hl, fit, bits⟩ := decodeNet_iff_bits.mp h
      refine ⟨hl, ?_⟩
      rw [encodeBits, ite_eq_left fit, Option.some.injEq]
      apply List.ext_getElem (by simp [len, hl])
      intro k _ hk
      rw [List.getElem_ofFn, bits k (by omega), codeInput, List.getElem?_eq_getElem hk]
      rfl
    · contradiction
  · rintro ⟨rfl, h⟩
    rw [decodeBits, ite_eq_left (encodeBits_length h)]
    unfold encodeBits at h
    split at h
    · rename_i fit
      cases Option.some.inj h
      refine decodeNet_iff_bits.mpr ⟨rfl, fit, fun k hk => ?_⟩
      simp [codeInput, hk]
    · contradiction

theorem decodeBits_encodeBits (h : encodeBits w gs = some bs) :
    decodeBits w gs.length bs = some gs := decodeBits_eq_some_iff.mpr ⟨rfl, h⟩

theorem encodeBits_decodeBits (h : decodeBits w n bs = some gs) :
    encodeBits w gs = some bs := (decodeBits_eq_some_iff.mp h).2

theorem codeInput_encodeBits (h : encodeBits w gs = some bs) :
    codeInput bs = encodeNet w gs := by
  have len := encodeBits_length h
  have hd := decodeBits_encodeBits h
  rw [decodeBits, ite_eq_left len] at hd
  funext k
  by_cases hk : k < gs.length * stride w
  · exact ((decodeNet_iff_bits.mp hd).2.2 k hk).symm
  · rw [encodeNet_outside (Nat.le_of_not_gt hk), codeInput, List.getElem?_eq_none (by omega)]
    rfl

-- Three complete records, with both addresses of the last comparison observable.
example : encodeBits 2 [.const true, .input 2, .cmp 0 2] = some
    [false, true, false, true, false, false, false,
     true, false, false, false, true, false, false,
     false, true, true, false, false, false, true] := by decide

example : encodeBits 0 [.const true] = none := by decide
example : encodeBits 2 [.input 4] = none := by decide
example : decodeBits 0 1 [false, true, false] = some [.const false] := by decide
example : decodeBits 0 2 [false, false, false, true, true, true] = none := by decide
example : decodeBits 1 1 [true, false, false, false, true] = none := by decide
example : decodeBits 2 1 [false, true, false, false, true, false, false] = none := by decide
example : decodeBits 0 1 [false, false] = none := by decide
example : decodeBits 0 1 [false, false, false, false] = none := by decide

#print axioms encodeBits_eq_none_iff
#print axioms encodeBits_exists_iff
#print axioms encodeBits_length
#print axioms decodeBits_eq_none_iff
#print axioms decodeBits_eq_some_iff
#print axioms decodeBits_encodeBits
#print axioms encodeBits_decodeBits
#print axioms codeInput_encodeBits

end CCV.Encoding
