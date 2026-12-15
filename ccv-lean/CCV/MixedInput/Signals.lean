import CCV.MixedInput.Network
import CCV.Encoding.ExtraStrings

namespace CCV.MixedInput
open Model Words Sharing Encoding.Extra.Mixed

variable {m n N i j p r : Nat} {b : Data m n N} {ds : Rows n N}

def flag (m n N : Nat) := pin m n N (4*n+2) 0
def ok (b : Data m n N) := (circuit m n N).eval (List.ofFn b.bits) (flag m n N)

theorem flag_lt (m n N : Nat) : flag m n N < (circuit m n N).size :=
  pin_lt m N (by unfold bands; omega) (by unfold pitch; omega)

private theorem flag_empty (b : Data m 0 N) : ok b = true ↔ ∃ ds, decode b = some ds := by
  change output b 2 0 = true ↔ _
  rw [output_zero b (by decide) (by decide), ite_eq_left rfl, decide_eq_true_eq]
  constructor
  · intro hn
    let d : Rows 0 N := fun i => Fin.elim0 i
    exact ⟨d, decode_iff.mpr ⟨fun i => Fin.elim0 i, hn, (wellTyped_rows d).mpr
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩⟩
  · exact fun ⟨_, h⟩ => (decode_iff.mp h).2.1

/-- No syntax, type, or realizability promise on the input bits. The shape
    conjunct is enough to justify pointer doubling for the second test. -/
theorem flag_iff (b : Data m n N) : ok b = true ↔ ∃ ds, decode b = some ds := by
  by_cases hn : n = 0
  · subst n; exact flag_empty b
  change output b (4*n+2) 0 = true ↔ _
  rw [output_pos b hn (by omega) (by unfold pitch; omega), display,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    accept, Expr.eval, Bool.and_eq_true, (panel_matches b).eval_isolate]
  constructor
  · rintro ⟨hs, ht⟩
    obtain ⟨_, d, h, _, hl⟩ := (eval_shapeTest b).mp hs
    exact ⟨d, decode_iff_shape.mpr ⟨hs, h,
      (slotsTest_eval (panel_matches b) h hl (links_hot h hl)).mp ht⟩⟩
  · rintro ⟨d, hd⟩
    obtain ⟨hs, h, ht⟩ := decode_iff_shape.mp hd
    have hl := ((wellTyped_rows d).mp (decode_iff.mp hd).2.2).2.1
    exact ⟨hs, (slotsTest_eval (panel_matches b) h hl (links_hot h hl)).mpr ht⟩

theorem flag_check (b : Data m n N) : ok b = true ↔
    3 ≤ N ∧ ∃ ds, Reads b ds ∧ (check (List.ofFn ds)).isSome = true := by
  rw [flag_iff]
  simp only [decode_iff, ← wellTyped_iff_check]
  exact ⟨fun ⟨d, h, hn, hw⟩ => ⟨hn, d, h, hw⟩,
    fun ⟨hn, d, h, hw⟩ => ⟨d, h, hn, hw⟩⟩

theorem flag_reads (h : Reads b ds) (hN : 3 ≤ N) : ok b = (check (List.ofFn ds)).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [flag_check, and_iff_right hN]
  exact ⟨fun ⟨_, g, hv⟩ => g.unique h ▸ hv, fun hv => ⟨ds, h, hv⟩⟩

theorem flag_reject (b : Data m n N) : ok b = false ↔ execute b = none := by
  rw [← Bool.not_eq_true, flag_iff, ← Option.isSome_iff_exists, execute_none_iff]
  cases decode b <;> simp

theorem flag_bits (m n N : Nat) (xs : List Bool) :
    (xs.length = inputs m n N ∧ (circuit m n N).eval xs (flag m n N) = true) ↔
      ∃ d, parseBits m n N xs = some d := by
  simp only [parseBits, Option.bind_eq_some_iff, Encoding.Extra.Tape.fromList_iff]
  constructor
  · rintro ⟨hlen, hy⟩
    unfold inputs at hlen
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (show
      (Encoding.Extra.Tape.fromList m (size m n N) ((N+5)*n) xs).isSome = true by
        rw [Encoding.Extra.Tape.fromList, dite_eq_left hlen]; rfl)
    obtain rfl := Encoding.Extra.Tape.fromList_iff.mp hb
    obtain ⟨d, hd⟩ := (flag_iff b).mp hy
    exact ⟨d, b, rfl, hd⟩
  · rintro ⟨d, b, rfl, hd⟩
    exact ⟨List.length_ofFn, (flag_iff b).mpr ⟨d, hd⟩⟩

private theorem port_eq (b : Data m n N) (hp : p < 2*n) (hj : j < pitch n) :
    output b p j = (port m n N (links m n N) p j).eval (panel b) := by
  rw [output_pos b (by omega) (by omega) hj, display, ite_eq_left hp]

def kindCol : Kind → Nat | .bit => 0 | .plane => 1

theorem kind_iff (h : Reads b ds) (hl : LinearRows ds) (hp : p < 2*n) (k : Kind) :
    output b p (kindCol k) = true ↔ (kindsOf (List.ofFn ds)).out p = some k := by
  rw [port_eq b hp (by cases k <;> simp only [kindCol, pitch] <;> omega)]
  cases k <;> exact kindBit_eval (panel_matches b) h hl (links_hot h hl) hp _

theorem presence (h : Reads b ds) (hl : LinearRows ds) (hp : p < 2*n) :
    output b p 2 = ((kindsOf (List.ofFn ds)).out p).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [port_eq b hp (by unfold pitch; omega), port, Expr.eval, Bool.or_eq_true,
    kindBit_eval (panel_matches b) h hl (links_hot h hl) hp,
    kindBit_eval (panel_matches b) h hl (links_hot h hl) hp]
  rcases (kindsOf (List.ofFn ds)).out p with _ | (_ | _) <;> simp

theorem address_iff (h : Reads b ds) (hw : WellTyped (List.ofFn ds))
    (hp : p < 2*n) (hr : r < 17*n) : output b p (r+3) = true ↔
      (Lift.Mixed.net b.input (List.ofFn ds)).ports.out p = some r := by
  rw [port_eq b hp (by unfold pitch; omega), port]
  exact address_eval start_law (panel_matches b) h hw (links_hot h ((wellTyped_rows ds).mp hw).2.1) hp r

theorem fee_iff (h : Reads b ds) (hi : i ≤ n) (hj : j ≤ n) :
    output b (2*n+i) j = true ↔ ((List.ofFn ds).take i).countP Lift.Mixed.fee = j := by
  by_cases hn : n = 0
  · subst n
    rw [show i = 0 by omega, show j = 0 by omega, output_zero b (by decide) (by decide)]
    simp
  rw [output_pos b hn (by omega) (by unfold pitch; omega), display,
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
    (panel_matches b).eval_isolate, paid_eval h hi]

theorem start_iff (h : Reads b ds) (hi : i ≤ n) (hj : j ≤ 17*n) :
    output b (3*n+1+i) j = true ↔
      (Lift.Mixed.net b.input ((List.ofFn ds).take i)).rows.length = j := by
  by_cases hn : n = 0
  · subst n
    rw [show i = 0 by omega, show j = 0 by omega, output_zero b (by decide) (by decide)]
    simp [Lift.Mixed.row_count]
  rw [output_pos b hn (by omega) (by unfold pitch; omega), display,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left, (panel_matches b).eval_isolate, start_eval h hi b.input]

#print axioms flag_check
#print axioms flag_reads
#print axioms flag_reject
#print axioms flag_bits
#print axioms kind_iff
#print axioms presence
#print axioms address_iff
#print axioms fee_iff
#print axioms start_iff

end CCV.MixedInput
