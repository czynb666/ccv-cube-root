import CCV.Encoding.Format

namespace CCV.Encoding

open Model Words

def encodeRow : BGate → Row
  | .pad => ⟨0, 0, 0⟩
  | .input i => ⟨1, i, 0⟩
  | .const b => ⟨2, b.toNat, 0⟩
  | .drop p => ⟨3, p, 0⟩
  | .copy p => ⟨4, p, 0⟩
  | .neg p => ⟨5, p, 0⟩
  | .cmp p q => ⟨6, p, q⟩

theorem encodeRow_tag_lt (g : BGate) : (encodeRow g).tag < 2 ^ 3 := by
  cases g <;> simp [encodeRow]

@[simp] theorem decode_encodeRow (g : BGate) : (encodeRow g).decode = some g := by
  cases g with
  | const b => cases b <;> rfl
  | _ => rfl

theorem Row.decode_eq_some_iff {r : Row} {g : BGate} :
    r.decode = some g ↔ r = encodeRow g := by
  constructor
  · rcases r with ⟨t, p, q⟩
    intro h
    simp only [Row.decode] at h
    split at h <;> (try split at h) <;> try contradiction
    all_goals
      cases Option.some.inj h
      simp only [encodeRow, Row.mk.injEq, true_and]
    all_goals try omega
    have : p = 0 ∨ p = 1 := by omega
    rcases this with rfl | rfl <;> simp <;> omega
  · rintro rfl
    exact decode_encodeRow g

/-- Syntactic errors only; the validity of port references is a separate check. -/
def Row.Malformed (r : Row) : Prop :=
  7 ≤ r.tag ∨ (r.tag = 0 ∧ r.p ≠ 0) ∨ (r.tag = 2 ∧ 1 < r.p) ∨
    (r.tag < 6 ∧ r.q ≠ 0)

theorem Row.decode_eq_none_iff {r : Row} : r.decode = none ↔ r.Malformed := by
  rcases r with ⟨t, p, q⟩
  simp only [Row.decode, Row.Malformed]
  split <;> (try split) <;> simp <;> try omega
  left
  simp_all
  omega

theorem decodeNet_eq_none_iff {w n : Nat} {x : Nat → Bool} :
    decodeNet w n x = none ↔ ∃ i, i < n ∧ (readRow w i x).Malformed := by
  induction n with
  | zero => simp [decodeNet]
  | succ n ih =>
    have h : decodeNet w (n + 1) x = none ↔
        decodeNet w n x = none ∨ (readRow w n x).decode = none := by
      rw [decodeNet]
      cases decodeNet w n x <;> cases (readRow w n x).decode <;> simp
    rw [h, ih, Row.decode_eq_none_iff]
    constructor
    · rintro (⟨i, hi, hm⟩ | hm)
      · exact ⟨i, by omega, hm⟩
      · exact ⟨n, by omega, hm⟩
    · rintro ⟨i, hi, hm⟩
      by_cases he : i = n
      · exact .inr (he ▸ hm)
      · exact .inl ⟨i, by omega, hm⟩

def FitsGate (w : Nat) (g : BGate) : Prop :=
  (encodeRow g).p < 2 ^ w ∧ (encodeRow g).q < 2 ^ w

def Fits (w : Nat) (gs : List BGate) : Prop := ∀ g ∈ gs, FitsGate w g

instance (w : Nat) (g : BGate) : Decidable (FitsGate w g) := by
  unfold FitsGate
  infer_instance

instance (w : Nat) (gs : List BGate) : Decidable (Fits w gs) := by
  unfold Fits
  infer_instance

theorem FitsGate.of_readRow {w i : Nat} {x : Nat → Bool} {g : BGate}
    (h : (readRow w i x).decode = some g) : FitsGate w g := by
  rw [FitsGate, ← Row.decode_eq_some_iff.mp h]
  exact ⟨val_lt _ _ _, val_lt _ _ _⟩

theorem Fits.of_decodeNet {w n : Nat} {x : Nat → Bool} {gs : List BGate}
    (h : decodeNet w n x = some gs) : Fits w gs := by
  obtain ⟨rfl, rows⟩ := decodeNet_iff.mp h
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
  exact FitsGate.of_readRow ((rows i hi).trans (List.getElem?_eq_getElem hi))

#print axioms Row.decode_eq_some_iff
#print axioms decodeNet_eq_none_iff
#print axioms Fits.of_decodeNet

end CCV.Encoding
