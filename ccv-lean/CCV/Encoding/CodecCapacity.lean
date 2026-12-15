import CCV.Encoding.CodecRow

namespace CCV.Encoding

open Model

variable {w n m : Nat} {gs : List BGate} {g : BGate}

/-- Exact condition, including zero-width fields and repeated external loads. -/
theorem fitsGate_iff : FitsGate w g ↔ (g = .const true → 0 < w) ∧
    (∀ a, g = .input a → a < 2 ^ w) ∧ ∀ p ∈ g.refs, p < 2 ^ w := by
  have one : 1 < 2 ^ w ↔ 0 < w := by
    cases w with
    | zero => decide
    | succ w =>
      have := Nat.two_pow_pos w
      rw [Nat.pow_succ]
      omega
  cases g with
  | const b => cases b <;> simp [FitsGate, encodeRow, BGate.refs, Nat.two_pow_pos, one]
  | _ => simp [FitsGate, encodeRow, BGate.refs, Nat.two_pow_pos]

theorem fits_iff : Fits w gs ↔ (.const true ∈ gs → 0 < w) ∧
    (∀ a, .input a ∈ gs → a < 2 ^ w) ∧ ∀ g ∈ gs, ∀ p ∈ g.refs, p < 2 ^ w := by
  constructor
  · intro h
    exact ⟨fun hg => (fitsGate_iff.mp (h _ hg)).1 rfl,
      fun a hg => (fitsGate_iff.mp (h _ hg)).2.1 a rfl,
      fun g hg => (fitsGate_iff.mp (h g hg)).2.2⟩
  · rintro ⟨hc, hi, hp⟩ g hg
    exact fitsGate_iff.mpr ⟨fun he => hc (he ▸ hg), fun a he => hi a (he ▸ hg), hp g hg⟩

/-- Width determined by the declared capacities alone: enough for both constants,
all `2*n` reserved port slots and all `m` external addresses. -/
def payloadWidth (n m : Nat) : Nat := (max (2 * n) m - 1).log2 + 1

theorem payloadWidth_le_iff : payloadWidth n m ≤ w ↔
    0 < w ∧ 2 * n ≤ 2 ^ w ∧ m ≤ 2 ^ w := by
  unfold payloadWidth
  by_cases h : max (2 * n) m - 1 = 0
  · rw [h]
    have := Nat.two_pow_pos w
    change 1 ≤ w ↔ _
    omega
  · change (max (2 * n) m - 1).log2 < w ↔ _
    rw [Nat.log2_lt h]
    cases w with
    | zero => simp; omega
    | succ w => omega

theorem Fits.of_topological (hn : gs.length ≤ n) (hw : payloadWidth n m ≤ w)
    (inputs : ∀ (i a : Nat), gs[i]? = some (BGate.input a) → a < m)
    (refs : ∀ {i : Nat} {g : BGate} {p : Nat}, gs[i]? = some g → p ∈ g.refs → p < 2 * i) :
    Fits w gs := by
  obtain ⟨hw, hn', hm⟩ := payloadWidth_le_iff.mp hw
  refine fits_iff.mpr ⟨fun _ => hw, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
    exact Nat.lt_of_lt_of_le (inputs i a hi) hm
  · intro g hg p hp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hg
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hi
    have := refs hi hp
    omega

#print axioms fits_iff
#print axioms payloadWidth_le_iff
#print axioms Fits.of_topological

end CCV.Encoding
