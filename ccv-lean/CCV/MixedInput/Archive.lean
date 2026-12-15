import CCV.MixedInput.Numbers
import CCV.Lift.Signature

namespace CCV.MixedInput
open Model Words Sharing Encoding.Extra.Mixed

variable {m n N p : Nat} {b : Data m n N} {ds : Rows n N} {s : Store (Val N)}

def readKind (n : Nat) (y : Panel) (p : Nat) : Option Kind :=
  if p < 2*n then if y p 0 then some .bit else if y p 1 then some .plane else none else none

def readPort (n : Nat) (y : Panel) (p : Nat) : Option Nat :=
  if p < 2*n ∧ y p 2 then some (number n y p) else none

/-- Parse each record in isolation. The circuit flag, rather than this total
    projection, is responsible for detecting malformed records. -/
def records (b : Data m n N) : Rows n N := fun i => (record b i).parse.getD .pad

theorem records_eq (h : Reads b ds) : records b = ds := by
  funext i
  rw [records, (h i).1, parse_code, Option.getD_some]

theorem accepted (ha : ok b = true) : Reads b (records b) ∧ 3 ≤ N ∧
    WellTyped (List.ofFn (records b)) := by
  obtain ⟨d, hd⟩ := (flag_iff b).mp ha
  have he := decode_iff.mp hd
  rwa [records_eq he.1]

theorem readKind_eq (h : Reads b ds) (hw : WellTyped (List.ofFn ds)) :
    readKind n (output b) = (kindsOf (List.ofFn ds)).out := by
  funext p
  rw [readKind]
  split
  next hp =>
    have hl := ((wellTyped_rows ds).mp hw).2.1
    have hb := kind_iff h hl hp .bit
    have ht := kind_iff h hl hp .plane
    simp only [kindCol] at hb ht
    simp only [hb, ht]
    rcases (kindsOf (List.ofFn ds)).out p with _ | (_ | _) <;> rfl
  next hp =>
    obtain ⟨s, hs⟩ := (wellTyped_iff_run b.input _).mp hw
    rw [Lift.Mixed.static_kinds hs]
    cases e : s.out p with
    | none => rfl
    | some v =>
      obtain ⟨ht, _, _, hv⟩ := run_linear hs
      rw [List.length_ofFn] at ht
      exact False.elim (hp (ht ▸ hv.bound p v e))

theorem port_info {gs : List (Gate N)} {x : Env} (he : run x gs = some s) (p : Nat) :
    ((Lift.Mixed.net x gs).ports.out p).isSome = (s.out p).isSome ∧
    ∀ r, (Lift.Mixed.net x gs).ports.out p = some r → r < (Lift.Mixed.net x gs).rows.length := by
  let A : Lift.Alg (Lift.Mixed.lang N) Unit := ⟨fun _ => (), fun _ _ => (), fun _ _ _ => ()⟩
  have h := ((Lift.Mixed.template N x).realize A (run_iff_trace.mp he)).port p
  exact ⟨h.shape, h.bound⟩

theorem readPort_eq (h : Reads b ds) (hw : WellTyped (List.ofFn ds)) :
    readPort n (output b) = (Lift.Mixed.net b.input (List.ofFn ds)).ports.out := by
  obtain ⟨s, he⟩ := (wellTyped_iff_run b.input _).mp hw
  funext p
  rw [readPort]
  by_cases hp : p < 2*n
  · obtain ⟨hs, hb⟩ := port_info he p
    simp only [and_iff_right hp, presence h ((wellTyped_rows ds).mp hw).2.1 hp,
      Lift.Mixed.static_kinds he, Option.isSome_map, ← hs]
    cases e : (Lift.Mixed.net b.input (List.ofFn ds)).ports.out p with
    | none => rfl
    | some r =>
      have hl := Lift.Mixed.row_bound b.input (List.ofFn ds)
      rw [List.length_ofFn] at hl
      rw [address_number h hw hp (Nat.lt_of_lt_of_le (hb _ e) hl) e]
      rfl
  · rw [ite_eq_right (fun a => hp a.1)]
    cases e : (Lift.Mixed.net b.input (List.ofFn ds)).ports.out p with
    | none => rfl
    | some r =>
      have ht : (Lift.Mixed.net b.input (List.ofFn ds)).ports.time = n :=
        (Lift.compile_time Gate.refs (Lift.Mixed.emit b.input) _).trans List.length_ofFn
      exact False.elim (hp (ht ▸ (Lift.Mixed.wiring he).2.2.1.bound p r e))

/-- The used list here is just the ordered concatenation of original input
    fields; its serialization is not used to compute the acceptance bit. -/
def static (b : Data m n N) : Option (Store Kind) :=
  if ok b then some ⟨n, readKind n (output b), (List.ofFn (records b)).flatMap Gate.refs⟩ else none

theorem static_eq (h : Reads b ds) (hn : 3 ≤ N) : static b = check (List.ofFn ds) := by
  rw [static, flag_reads h hn, records_eq h, check_eq_map_run b.input]
  cases he : run b.input (List.ofFn ds) with
  | none => rfl
  | some s =>
    have hw := (wellTyped_iff_run b.input _).mpr ⟨s, he⟩
    have hk := readKind_eq h hw
    have ho : (kindsOf (List.ofFn ds)).out = s.kinds.out := funext (Lift.Mixed.static_kinds he)
    obtain ⟨ht, hu, _⟩ := run_linear he
    rw [List.length_ofFn] at ht
    rw [hk, ho, ← hu]
    change some (Store.mk n s.kinds.out s.used) = some s.kinds
    rw [← ht]
    rfl

theorem static_execute (b : Data m n N) : static b = (execute b).map Store.kinds := by
  cases ha : ok b with
  | false => rw [static, ha, (flag_reject b).mp ha]; rfl
  | true =>
    obtain ⟨d, hd⟩ := (flag_iff b).mp ha
    obtain ⟨h, hn, _⟩ := decode_iff.mp hd
    rw [static_eq h hn, check_eq_map_run b.input, execute, hd, Option.bind_some]

theorem accepted_layout (b : Data m n N) : ok b = true ↔
    ∃ d s, Reads b d ∧ 3 ≤ N ∧ run b.input (List.ofFn d) = some s ∧
      readKind n (output b) = s.kinds.out ∧
      readPort n (output b) = (Lift.Mixed.net b.input (List.ofFn d)).ports.out ∧
      (∀ p, p < 2*n → output b p 2 = (s.out p).isSome) ∧
      (∀ i, i ≤ n → feeAt n (output b) i = ((List.ofFn d).take i).countP Lift.Mixed.fee) ∧
      (∀ i, i ≤ n → startAt n (output b) i =
        (Lift.Mixed.net b.input ((List.ofFn d).take i)).rows.length) := by
  constructor
  · intro ha
    obtain ⟨h, hn, hw⟩ := accepted ha
    obtain ⟨s, he⟩ := (wellTyped_iff_run b.input _).mp hw
    refine ⟨records b, s, h, hn, he, (readKind_eq h hw).trans (funext (Lift.Mixed.static_kinds he)),
      readPort_eq h hw, ?_, fun _ hi => feeAt_eq h hi, fun _ hi => startAt_eq h hi⟩
    intro p hp
    rw [presence h ((wellTyped_rows _).mp hw).2.1 hp, Lift.Mixed.static_kinds he, Option.isSome_map]
  · rintro ⟨d, s, h, hn, he, _⟩
    exact (flag_iff b).mpr ⟨d, decode_iff.mpr ⟨h, hn, (wellTyped_iff_run _ _).mpr ⟨s, he⟩⟩⟩

#print axioms accepted
#print axioms readKind_eq
#print axioms readPort_eq
#print axioms static_eq
#print axioms static_execute
#print axioms accepted_layout

end CCV.MixedInput
