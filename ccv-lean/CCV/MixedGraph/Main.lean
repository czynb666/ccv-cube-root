import CCV.MixedGraph.Depth

namespace CCV.MixedGraph
open Encoding.Extra.Mixed (Data execute Reads encode Covered execute_encode)
open MixedInput (inputs ok Answer)
open Model (Val Kind Store)

variable {m P k : Nat} (hn : 3 ≤ k+1)

theorem solve_data (b : Data m P (k+1)) :
    solve hn m P (List.ofFn b.bits) = (execute b).map Store.out := by
  rw [solve, ite_eq_left (show (List.ofFn b.bits).length = inputs m P (k+1) from List.length_ofFn),
    simulation,raw_result]

theorem solve_encode {ds : Encoding.Extra.Mixed.Rows P (k+1)} (x : Fin m → Bool) (hc : Covered m ds) :
    solve hn m P (List.ofFn (encode x ds hc).bits) =
      (Model.run (Encoding.Extra.extend x) (List.ofFn ds)).map Store.out := by
  rw [solve_data,execute_encode x hc hn]

theorem reject_iff (m P : Nat) (xs : List Bool) : solve hn m P xs = none ↔
    xs.length ≠ inputs m P (k+1) ∨ ∃ b : Data m P (k+1), xs = List.ofFn b.bits ∧ execute b = none := by
  constructor
  · intro h
    by_cases he : xs.length = inputs m P (k+1)
    · cases hb : Encoding.Extra.Tape.fromList m (Encoding.Extra.Mixed.size m P (k+1)) (((k+1)+5)*P) xs with
      | none => exact False.elim (Encoding.Extra.Tape.fromList_none.mp hb he)
      | some b =>
        obtain rfl := Encoding.Extra.Tape.fromList_iff.mp hb
        rw [solve_data] at h
        exact .inr ⟨b,rfl,Option.map_eq_none_iff.mp h⟩
    · exact .inl he
  · rintro (he | ⟨b,rfl,hb⟩)
    · rw [solve,ite_eq_right he]
    · rw [solve_data,hb,Option.map_none]

theorem flag_bit (b : Data m P (k+1)) :
    (net hn m P).eval (List.ofFn b.bits) (pins hn m P).flag = false ↔ execute b = none := by
  have h := (output_bounds hn m P).1
  have he : (net hn m P).eval (List.ofFn b.bits) (pins hn m P).flag = ok b :=
    ((BooleanGraph.pin_spec _ h.1 h.2).2 _).trans (flag_eq hn b)
  rw [he,MixedInput.flag_reject]

theorem copied_bits {C : Replay.Dag} {D i : Nat} {xs : List Bool} {r : MixedOut.Archive (k+1)}
    {b : Data m P (k+1)} {s : Store (Val (k+1))} {ρ : Sharing.Env}
    (hr : MixedOut.Reports (Sharing.dagTrace C xs) ρ C.size D b r)
    (hw : Within C D P r) (hs : execute b = some s) (hi : i < 2*P) :
    let v := (BooleanGraph.bounded C D).eval xs
    let w := (rewire r (BooleanGraph.pin C D)).row i
    (∀ t : Option Kind, v (w.kind t) = true ↔ (s.out i).map Val.kind = t) ∧
    ∀ x : Option (Val (k+1)), v (w.value x) = true ↔ s.out i = x := by
  have h := (hr.accepted hs).port i hi
  constructor
  · intro t
    have ht := (hw.2 i hi).1 t
    change (BooleanGraph.bounded C D).eval xs (BooleanGraph.pin C D ((r.row i).kind t)) = true ↔ _
    rw [(BooleanGraph.pin_spec C ht.1 ht.2).2 xs]
    exact h.kind_iff t
  · intro x
    have hx := (hw.2 i hi).2 x
    change (BooleanGraph.bounded C D).eval xs (BooleanGraph.pin C D ((r.row i).value x)) = true ↔ _
    rw [(BooleanGraph.pin_spec C hx.1 hx.2).2 xs]
    exact h.value_iff x

/-- On acceptance the type and value bits are physically present for every
    archived port, including absent and already consumed ports. -/
theorem archive_bits {b : Data m P (k+1)} {s : Store (Val (k+1))} (hs : execute b = some s)
    {i : Nat} (hi : i < 2*P) :
    let v := (net hn m P).eval (List.ofFn b.bits)
    let w := (pins hn m P).row i
    (∀ t : Option Kind, v (w.kind t) = true ↔ (s.out i).map Val.kind = t) ∧
    ∀ x : Option (Val (k+1)), v (w.value x) = true ↔ s.out i = x := by
  have ha : ok b = true := by
    cases he : ok b with
    | true => rfl
    | false => rw [(MixedInput.flag_reject b).mp he] at hs; contradiction
  exact copied_bits (graph_spec hn ha).2.2 (output_bounds hn m P) hs hi

/-- Mixed networks as a family of explicit fan-in-two DAGs. This does not
    assert a space bound for generating the DAGs from their dimensions. -/
theorem fixed_family (a : Nat) : ∃ e c, ∀ m P k (hn : 3 ≤ k+1), m ≤ (P+(k+1)+2)^a →
    let C := net hn m P
    let r := pins hn m P
    let b := Capacity.blocks P
    C.inputs = inputs m P (k+1) ∧ C.size ≤ (P+(k+1)+2)^e ∧
    (P < b^3 ∧ (b-1)^3 ≤ P) ∧ Within C (limit m P k) P r ∧
    (∀ i, i < C.size → C.depth i ≤ b * (c * Replay.sizeBits (P+(k+1)) ^ 4)) ∧
    (∀ u : Data m P (k+1), let v := C.eval (List.ofFn u.bits)
      (v r.flag = false ↔ execute u = none) ∧ ∀ i, i < 2*P → ∀ x,
      (v r.flag && v ((r.row i).value x)) = true ↔ ∃ s, execute u = some s ∧ s.out i = x) ∧
    ∀ xs (y : Answer (k+1)), solve hn m P xs = some y ↔ ∃ u : Data m P (k+1), ∃ ds s,
      xs = List.ofFn u.bits ∧ Reads u ds ∧ 3 ≤ k+1 ∧ Model.run u.input (List.ofFn ds) = some s ∧ s.out = y := by
  obtain ⟨e,c,h⟩ := budget a
  refine ⟨e,c,?_⟩
  intro m P k hn hm C r b
  obtain ⟨hs,hd⟩ := h m P k hn hm
  exact ⟨rfl,hs,Capacity.blocks_spec P,pin_bounds hn m P,
    fun _ hi => Nat.le_trans (BooleanGraph.bounded_depth _ hi) hd,
    fun u => ⟨flag_bit hn u,fun _ hi x => value_bit hn u hi x⟩,solve_iff hn m P⟩

#print axioms solve_data
#print axioms solve_encode
#print axioms reject_iff
#print axioms flag_bit
#print axioms archive_bits
#print axioms fixed_family

end CCV.MixedGraph
