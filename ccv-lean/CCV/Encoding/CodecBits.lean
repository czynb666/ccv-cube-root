import CCV.Encoding.CodecRow

namespace CCV.Encoding

open Model Words

variable {w i k : Nat} {x : Nat → Bool} {g : BGate} {gs : List BGate}

/-- Read back any bit of a little-endian slice. -/
theorem testBit_val_var (x : Nat → Bool) (base : Nat) (hk : k < w) :
    (val x w (fun j => .var (base + j))).testBit k = x (base + k) := by
  induction w with
  | zero => omega
  | succ w ih =>
    have h := val_lt x w (fun j => .var (base + j))
    by_cases hl : k < w
    · rw [← ih hl, val]
      have eq := Nat.testBit_mod_two_pow
        (val x w (fun j => .var (base + j)) + 2 ^ w * (x (base + w)).toNat) w k
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, decide_eq_true hl,
        Bool.true_and] at eq
      exact eq.symm
    · have : k = w := by omega
      subst k
      rw [val, Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
        Nat.div_eq_of_lt h, Nat.zero_add, Expr.eval]
      cases x (base + w) <;> rfl

private theorem field_eq {base v : Nat} (hv : v < 2 ^ w)
    (h : ∀ k, k < w → v.testBit k = x (base + k)) :
    val x w (fun j => .var (base + j)) = v := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < w
  · exact (testBit_val_var x base hk).trans (h k hk).symm
  · have le : 2 ^ w ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (val_lt x w _) le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv le)]

/-- Bit at offset `k` in the concatenation of the three fields. -/
def Row.bit (r : Row) (w k : Nat) : Bool :=
  if k < 3 then r.tag.testBit k
  else if k < 3 + w then r.p.testBit (k - 3)
  else r.q.testBit (k - (3 + w))

theorem readRow_bit (x : Nat → Bool) (i : Nat) (hk : k < stride w) :
    (readRow w i x).bit w k = x (i * stride w + k) := by
  unfold stride at hk
  unfold Row.bit readRow
  split
  · exact testBit_val_var x _ ‹_›
  · split
    · rw [testBit_val_var x (i * stride w + 3) (show k - 3 < w by omega)]
      congr 1
      omega
    · rw [testBit_val_var x (i * stride w + 3 + w) (show k - (3 + w) < w by omega)]
      congr 1
      omega

theorem readRow_decode_iff : (readRow w i x).decode = some g ↔
    FitsGate w g ∧ ∀ k, k < stride w → (encodeRow g).bit w k = x (i * stride w + k) := by
  constructor
  · intro h
    refine ⟨FitsGate.of_readRow h, fun k hk => ?_⟩
    rw [← Row.decode_eq_some_iff.mp h, readRow_bit x i hk]
  · rintro ⟨fit, bits⟩
    have ht : (readRow w i x).tag = (encodeRow g).tag := by
      apply field_eq (encodeRow_tag_lt g)
      intro j hj
      simpa [Row.bit, hj] using bits j (by unfold stride; omega)
    have hp : (readRow w i x).p = (encodeRow g).p := by
      apply field_eq fit.1
      intro j hj
      have h := bits (3 + j) (by unfold stride; omega)
      rw [Row.bit, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
        ← Nat.add_assoc] at h
      exact h
    have hq : (readRow w i x).q = (encodeRow g).q := by
      apply field_eq fit.2
      intro j hj
      have h := bits (3 + w + j) (by unfold stride; omega)
      rw [Row.bit, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
        ← Nat.add_assoc, ← Nat.add_assoc] at h
      exact h
    apply Row.decode_eq_some_iff.mpr
    change readRow w i x = ⟨(encodeRow g).tag, (encodeRow g).p, (encodeRow g).q⟩
    rw [← ht, ← hp, ← hq]

/-- Total random-access encoding; missing rows are zero pads. Use `Fits` to
rule out truncation of a payload, or use the checked finite encoder. -/
def encodeNet (w : Nat) (gs : List BGate) (k : Nat) : Bool :=
  (encodeRow (gs[k / stride w]?.getD .pad)).bit w (k % stride w)

theorem encodeNet_at (hg : gs[i]? = some g) (hk : k < stride w) :
    encodeNet w gs (i * stride w + k) = (encodeRow g).bit w k := by
  have hs : 0 < stride w := by unfold stride; omega
  rw [encodeNet, Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hk,
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk, hg]
  rfl

theorem encodeNet_outside (hk : gs.length * stride w ≤ k) : encodeNet w gs k = false := by
  have hs : 0 < stride w := by unfold stride; omega
  have h : gs.length ≤ k / stride w := (Nat.le_div_iff_mul_le hs).mpr hk
  rw [encodeNet, List.getElem?_eq_none h]
  simp [encodeRow, Row.bit]

variable {n : Nat}

/-- A successful parse has exactly one representation on the observed prefix.
The rest of the input is unrestricted. -/
theorem decodeNet_iff_bits :
    decodeNet w n x = some gs ↔ gs.length = n ∧ Fits w gs ∧
      ∀ k, k < n * stride w → encodeNet w gs k = x k := by
  constructor
  · intro h
    obtain ⟨len, rows⟩ := decodeNet_iff.mp h
    refine ⟨len, Fits.of_decodeNet h, fun k hk => ?_⟩
    have hs : 0 < stride w := by unfold stride; omega
    have hi := (Nat.div_lt_iff_lt_mul hs).mpr hk
    have hj := Nat.mod_lt k hs
    have hg := List.getElem?_eq_getElem (l := gs) (len ▸ hi : k / stride w < gs.length)
    have hb := (readRow_decode_iff.mp ((rows _ hi).trans hg)).2 _ hj
    have split : k / stride w * stride w + k % stride w = k := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    rw [← split, encodeNet_at hg hj]
    exact hb
  · rintro ⟨len, fit, bits⟩
    refine decodeNet_iff.mpr ⟨len, fun i hi => ?_⟩
    have hj : i < gs.length := by omega
    rw [List.getElem?_eq_getElem hj, readRow_decode_iff]
    refine ⟨fit _ (List.getElem_mem hj), fun k hk => ?_⟩
    have le := Nat.mul_le_mul_right (stride w) (show i + 1 ≤ n from hi)
    rw [Nat.succ_mul] at le
    rw [← bits _ (by omega), encodeNet_at (List.getElem?_eq_getElem hj) hk]

theorem decodeNet_encodeNet (h : Fits w gs) :
    decodeNet w gs.length (encodeNet w gs) = some gs :=
  decodeNet_iff_bits.mpr ⟨rfl, h, fun _ _ => rfl⟩

theorem readRow_encodeNet (hg : gs[i]? = some g) (fit : FitsGate w g) :
    readRow w i (encodeNet w gs) = encodeRow g := by
  rw [← Row.decode_eq_some_iff, readRow_decode_iff]
  exact ⟨fit, fun _ hk => (encodeNet_at hg hk).symm⟩

/-- Providing an upper bound on the row count adds exactly the required zero pads. -/
theorem decodeNet_encodeNet_padded (fit : Fits w gs) (hn : gs.length ≤ n) :
    decodeNet w n (encodeNet w gs) = some (gs ++ List.replicate (n - gs.length) .pad) := by
  refine decodeNet_iff.mpr ⟨by simp [Nat.add_sub_of_le hn], fun i hi => ?_⟩
  by_cases hg : i < gs.length
  · rw [List.getElem?_append_left hg]
    exact (decodeNet_iff.mp (decodeNet_encodeNet fit)).2 i hg
  · have he : (gs ++ List.replicate (n - gs.length) .pad)[i]? = some .pad := by
      rw [List.getElem?_append_right (by omega)]
      simp [show i - gs.length < n - gs.length by omega]
    rw [he, readRow_decode_iff]
    refine ⟨⟨Nat.two_pow_pos _, Nat.two_pow_pos _⟩, fun k _ => ?_⟩
    have le := Nat.mul_le_mul_right (stride w) (Nat.le_of_not_gt hg)
    rw [encodeNet_outside (by omega)]
    simp [encodeRow, Row.bit]

theorem decodeNet_capacity_iff :
    (∃ x, decodeNet w n x = some gs) ↔ gs.length = n ∧ Fits w gs := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(decodeNet_iff.mp hx).1, Fits.of_decodeNet hx⟩
  · rintro ⟨rfl, fit⟩
    exact ⟨_, decodeNet_encodeNet fit⟩

theorem decodeNet_eq_of_bits {y : Nat → Bool}
    (h : ∀ k, k < n * stride w → x k = y k) : decodeNet w n x = decodeNet w n y := by
  have eq (gs : List BGate) : decodeNet w n x = some gs ↔ decodeNet w n y = some gs := by
    rw [decodeNet_iff_bits, decodeNet_iff_bits]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun k => forall_congr' fun hk => by rw [h k hk]
  cases hx : decodeNet w n x with
  | some gs => exact ((eq _).mp hx).symm
  | none =>
    cases hy : decodeNet w n y with
    | some gs => rw [hx] at eq; exact (eq _).mpr hy
    | none => rfl

#print axioms readRow_decode_iff
#print axioms encodeNet_at
#print axioms decodeNet_iff_bits
#print axioms decodeNet_encodeNet
#print axioms readRow_encodeNet
#print axioms decodeNet_encodeNet_padded
#print axioms decodeNet_capacity_iff
#print axioms decodeNet_eq_of_bits

end CCV.Encoding
