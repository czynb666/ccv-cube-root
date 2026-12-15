import CCV.MixedInput.Archive

namespace CCV.MixedInput
open Model Words Sharing Encoding.Extra.Mixed

variable {m n N p q j u : Nat} {b : Data m n N} {ds : Rows n N} {s : Store (Val N)}

def lane (n q : Nat) := 8*n+5+q

theorem routed_eq (b : Data m n N) (hq : q < 2*n) (hj : j < pitch n) :
    output b (lane n q) j = (routed m n N (links m n N) q j).eval (panel b) := by
  rw [lane, output_frame b (by omega) (by unfold bands; omega) hj, frame, ite_eq_right (by omega),
    ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem used_iff (h : Reads b ds) (hp : p < 2*n) :
    output b (lane n p) 0 = true ↔ p ∈ (List.ofFn ds).flatMap Gate.refs := by
  have row (i : Fin n) :
      (header m n N i.val fun r => .lit (decide (p ∈ portList r))).eval (panel b) = true ↔
        p ∈ (ds i).refs := by
    rw [(panel_matches b).eval_header i, (h i).1, portList_code, Expr.eval, decide_eq_true_eq]
  rw [routed_eq b hp (by unfold pitch; omega), routed, usedBit, Encoding.eval_anyTree, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨ds ⟨i,hi⟩, List.mem_ofFn.mpr ⟨_, rfl⟩, (row ⟨i,hi⟩).mp he⟩
  · rintro ⟨g, hg, he⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact ⟨_, i.isLt, (row i).mpr he⟩

theorem live_iff (h : Reads b ds) (he : run b.input (List.ofFn ds) = some s) (hp : p < 2*n) :
    output b (lane n p) 3 = true ↔ s.Live p := by
  have hw := (wellTyped_iff_run _ _).mpr ⟨s, he⟩
  have hl := ((wellTyped_rows ds).mp hw).2.1
  have eq := routed_eq b hp (j := 0) (by unfold pitch; omega)
  rw [routed] at eq
  rw [routed_eq b hp (by unfold pitch; omega), routed, Expr.eval, Bool.and_eq_true,
    ← output_pos b (by omega) (by omega) (by unfold pitch; omega), Expr.eval,
    ← eq, Bool.not_eq_true', ← Bool.not_eq_true, used_iff h hp, presence h hl hp,
    Lift.Mixed.static_kinds he, Option.isSome_map, Option.isSome_iff_exists, Store.Live,
    (run_linear he).2.1]

def source (x : Env) : Gate N → Bool
  | .input i => x i
  | .const c => c
  | _ => false

def loadAt (n : Nat) (y : Panel) (i : Nat) := y (lane n (2*i)) 2

theorem loadAt_eq (h : Reads b ds) (i : Fin n) : loadAt n (output b) i = source b.input (ds i) := by
  rw [loadAt, routed_eq b (by omega) (by unfold pitch; omega), routed, sourceBit,
    show 2*i.val/2 = i.val by omega, (panel_matches b).eval_header i, (h i).1]
  have hu := (h i).2
  cases e : ds i with
  | input k =>
    rw [e] at hu
    change k < m at hu
    have hh := (panel_matches b) k (Nat.lt_of_lt_of_le hu (Nat.le_add_right m _))
    simp [blank, code, hu, Expr.eval, Encoding.Extra.Tape.input, hh, source]
  | const c => cases c <;> rfl
  | load t => cases t <;> rfl
  | _ => rfl

theorem emit_eq (h : Reads b ds) (i : Fin n) :
    Lift.Mixed.emit (fun _ => loadAt n (output b) i) (ds i) = Lift.Mixed.emit b.input (ds i) := by
  rw [loadAt_eq h i]
  cases ds i <;> rfl

private theorem relay_iff (h : Reads b ds) (i : Fin n) (u : Nat) (f : Nat → Expr) :
    (relay m n N i.val u f).eval (panel b) = true ↔
      ∃ p, p < 2*n ∧ (ds i).refs[u]? = some p ∧ (f p).eval (panel b) = true := by
  simp only [relay, Encoding.eval_anyTree, Expr.eval, Bool.and_eq_true, wire,
    (panel_matches b).eval_header i, (h i).1, portList_code, decide_eq_true_eq]

private theorem relay_at (h : Reads b ds) (i : Fin n) (hp : p < 2*n)
    (he : (ds i).refs[u]? = some p) (f : Nat → Expr) :
    (relay m n N i.val u f).eval (panel b) = (f p).eval (panel b) := by
  apply Bool.eq_iff_iff.mpr
  rw [relay_iff h]
  simp only [he, Option.some.injEq]
  exact ⟨fun ⟨_, _, eq, hv⟩ => eq.symm ▸ hv, fun hv => ⟨p, hp, rfl, hv⟩⟩

def operand (n : Nat) (y : Panel) (i u : Nat) : Option Nat :=
  let w := y (lane n (2*i+u))
  if w 1 then some (val w (numBits n) (fun j => .var (j+4))) else none

theorem operand_route (h : Reads b ds) (hl : LinearRows ds) (i : Fin n) (hu : u < 2) :
    operand n (output b) i u = (ds i).refs[u]?.bind (readPort n (output b)) := by
  have hq : 2*i.val+u < 2*n := by omega
  have get (j : Nat) (hj : j < pitch n) := routed_eq b hq hj
  have e1 := get 1 (by unfold pitch; omega)
  have hd : (2*i.val+u)/2 = i.val := by omega
  have hm : (2*i.val+u)%2 = u := by omega
  rw [routed, hd, hm] at e1
  simp only [operand, e1]
  cases he : (ds i).refs[u]? with
  | none =>
    rw [ite_eq_right (by rw [relay_iff h]; simp [he])]
    rfl
  | some p =>
    have hp : p < 2*n := by
      have := (hl i).1.2 p (List.mem_iff_getElem?.mpr ⟨u, he⟩)
      omega
    rw [relay_at h i hp he, ← output_pos b (by omega) (by omega) (by unfold pitch; omega),
      Option.bind_some, readPort]
    simp only [hp, true_and]
    split
    · apply congrArg some
      apply Encoding.Extra.val_congr
      intro j hj
      have := bits_le n
      rw [Expr.eval, Expr.eval, get (j+4) (by unfold pitch; omega), routed, hd, hm,
        relay_at h i hp he, output_frame b (by omega) (by unfold bands; omega) (by unfold pitch; omega),
        frame, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rfl

theorem operand_eq (h : Reads b ds) (hw : WellTyped (List.ofFn ds)) (i : Fin n) (hu : u < 2) :
    operand n (output b) i u = (ds i).refs[u]?.bind (Lift.Mixed.net b.input (List.ofFn ds)).ports.out := by
  rw [operand_route h ((wellTyped_rows ds).mp hw).2.1 i hu, readPort_eq h hw]

def localPort (n : Nat) (y : Panel) (i : Nat) (g : Gate N) (p : Nat) : Option Nat :=
  operand n y i (if g.refs[0]? = some p then 0 else 1)

theorem localPort_eq (h : Reads b ds) (hw : WellTyped (List.ofFn ds)) (i : Fin n)
    (hp : p ∈ (ds i).refs) : localPort n (output b) i (ds i) p =
      (Lift.Mixed.net b.input (List.ofFn ds)).ports.out p := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
  have hlen : (ds i).refs.length ≤ 2 := by cases ds i <;> simp [Gate.refs]
  have hj' := (List.getElem?_eq_some_iff.mp hj).1
  rw [localPort]
  split
  next e => rw [operand_eq h hw i (by decide), e, Option.bind_some]
  next e =>
    have hn : j ≠ 0 := fun he => e (he ▸ hj)
    rw [show j = 1 by omega] at hj
    rw [operand_eq h hw i (by decide), hj, Option.bind_some]

#print axioms used_iff
#print axioms live_iff
#print axioms loadAt_eq
#print axioms operand_eq
#print axioms localPort_eq

end CCV.MixedInput
