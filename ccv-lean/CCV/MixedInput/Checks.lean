import CCV.MixedInput.Bridge

namespace CCV.MixedInput.Checks
open Model Encoding.Extra.Mixed

def exampleRows : Rows 10 3 := fun i => match i.val with
  | 0 => .input 0
  | 1 => .const false
  | 2 => .pack 0 1 0 2
  | 3 => .perm (fun a => a+1) 4
  | 4 => .copy 6
  | 5 => .copy 8
  | 6 => .dual 10
  | 7 => .split 1 12
  | 8 => .cmp 14 15
  | _ => .drop 16

theorem fit : Covered 1 exampleRows := by unfold Covered Bounded; decide +kernel
theorem legal : WellTyped (List.ofFn exampleRows) := by decide +kernel

def sample (x : Bool) := encode (fun _ => x) exampleRows fit

theorem read_sample (x : Bool) : Reads (sample x) exampleRows := reads_encode _ fit

theorem buses (x : Bool) :
    let b := sample x
    let y := output b
    ok b = true ∧ loadAt 10 y (0 : Fin 10) = x ∧ feeAt 10 y 10 = 4 ∧ startAt 10 y 10 = 55 ∧
    readKind 10 y 10 = some .plane ∧ readKind 10 y 17 = some .bit ∧
    readPort 10 y 6 = some 13 ∧ readPort 10 y 10 = some 13 ∧ readPort 10 y 11 = none ∧
    readPort 10 y 17 = some 54 ∧ operand 10 y (6 : Fin 10) 0 = some 13 ∧
    operand 10 y (6 : Fin 10) 1 = none ∧ operand 10 y (8 : Fin 10) 1 = some 37 := by
  let h := read_sample x
  dsimp only
  rw [flag_reads h (by decide), (wellTyped_iff_check _).mp legal, (totals h).1, (totals h).2,
    readKind_eq h legal, readPort_eq h legal, loadAt_eq h (0 : Fin 10),
    operand_eq h legal (6 : Fin 10) (u := 0) (by decide),
    operand_eq h legal (6 : Fin 10) (u := 1) (by decide),
    operand_eq h legal (8 : Fin 10) (u := 1) (by decide)]
  cases x <;> decide +kernel

theorem archive_live (x : Bool) :
    let y := output (sample x)
    y 10 2 = true ∧ y (lane 10 10) 3 = false ∧ y (lane 10 17) 3 = true := by
  let h := read_sample x
  obtain ⟨s, he⟩ := (wellTyped_iff_run (sample x).input _).mp legal
  have hl := ((wellTyped_rows _).mp legal).2.1
  dsimp only
  rw [← Bool.not_eq_true, live_iff h he (p := 10) (by decide), live_iff h he (p := 17) (by decide),
    presence h hl (p := 10) (by decide), Store.Live, Store.Live, (run_linear he).2.1]
  refine ⟨by decide +kernel, fun e => e.2 (by decide +kernel), ?_, by decide +kernel⟩
  rw [← Option.isSome_iff_exists, ← Option.isSome_map (f := Val.kind), ← Lift.Mixed.static_kinds he]
  decide +kernel

theorem values (x : Bool) :
    let z := interpret (a := 2) (by decide) (sample x)
    z.bind (fun f => f 10) = some (.plane (if x then .atom 1 else .bot)) ∧
    z.bind (fun f => f 16) = some (.bit (!x)) ∧ z.bind (fun f => f 17) = some (.bit true) := by
  dsimp only [sample]
  rw [interpret_encode]
  cases x <;> decide +kernel

def wrong : Rows 4 3 := fun i => match i.val with
  | 0 => .load .top
  | 1 => .copy 0
  | 2 => .copy 2
  | _ => .neg 4

def vacant : Rows 2 3 := fun i => if i.val = 0 then .pad else .copy 0
def collision : Rows 2 3 := fun i => if i.val = 0 then .load .bot else .perm (fun _ => 0) 0
def reuse : Rows 2 3 := fun i => if i.val = 0 then .const true else .cmp 0 0

theorem fails_slots :
    ∃ b : Data 0 4 3, (shapeTest 0 4 3).eval b.env = true ∧ ok b = false := by
  have hc : Covered 0 wrong := by unfold Covered Bounded; decide +kernel
  let x : Fin 0 → Bool := fun _ => false
  have h := reads_encode x hc
  refine ⟨encode x wrong hc, (eval_shapeTest _).mpr ⟨by decide, wrong, h, ?_, ?_⟩, ?_⟩
  · decide +kernel
  · unfold LinearRows; decide +kernel
  · rw [flag_reads h (by decide)]; decide +kernel

theorem rejects :
    let x : Fin 0 → Bool := fun _ => false
    ok (encode x vacant (by unfold Covered Bounded; decide +kernel)) = false ∧
    ok (encode x collision (by unfold Covered Bounded; decide +kernel)) = false ∧
    ok (encode x reuse (by unfold Covered Bounded; decide +kernel)) = false := by
  dsimp only
  rw [flag_reads (reads_encode _ _) (by decide), flag_reads (reads_encode _ _) (by decide),
    flag_reads (reads_encode _ _) (by decide)]
  decide +kernel

theorem garbage : ok (⟨fun _ => true⟩ : Data 0 1 3) = false := by
  let b : Data 0 1 3 := ⟨fun _ => true⟩
  have bad : ((record b 0).decode 0).isSome = false := by decide +kernel
  rw [← Bool.not_eq_true, flag_iff]
  rintro ⟨d, hd⟩
  exact Bool.false_ne_true (bad.symm.trans ((decode_iff.mp hd).1.complete 0))

theorem empty (m N : Nat) (b : Data m 0 N) :
    ok b = decide (3 ≤ N) ∧ feeAt 0 (output b) 0 = 0 ∧ startAt 0 (output b) 0 = 0 := by
  let d : Rows 0 N := fun i => Fin.elim0 i
  have h : Reads b d := fun i => Fin.elim0 i
  change output b 2 0 = _ ∧ _
  rw [output_zero b (by decide) (by decide), (totals h).1, (totals h).2, Lift.Mixed.row_count]
  simp

#print axioms buses
#print axioms archive_live
#print axioms values
#print axioms fails_slots
#print axioms rejects
#print axioms garbage
#print axioms empty

end CCV.MixedInput.Checks
