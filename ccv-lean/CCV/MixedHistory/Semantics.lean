import CCV.MixedHistory.Selector

namespace CCV.MixedHistory
open Model FullGraph HistoryVerifier LayerCursor
open Encoding.Extra.Mixed (Data Reads execute execute_iff execute_linear)
open MixedRoots (Root)

variable {m P N k e c d : Nat} {xs : List Bool}

def asBit : Option (Val N) → Option Bool
  | some (.bit b) => some b
  | _ => none

def archive (s : Store (Val N)) : Archive := fun p => asBit (s.out p)

theorem archive_some_iff (s : Store (Val N)) (p : Nat) (b : Bool) :
    archive s p = some b ↔ s.out p = some (.bit b) := by
  unfold archive
  rcases s.out p with _ | (v | u) <;> simp [asBit]

/-- Independent of all address and evaluation programs. The supplied
    string contains the external bits and the actual consuming records. -/
def legal (m P N : Nat) : Semantics := fun xs out =>
  3 ≤ N ∧ ∃ b : Data m P N, ∃ ds s, xs = List.ofFn b.bits ∧ Reads b ds ∧
    Model.run b.input (List.ofFn ds) = some s ∧ archive s = out

theorem legal_length {out : Archive} (h : legal m P N xs out) :
    xs.length = MixedInput.inputs m P N := by
  obtain ⟨_,b,_,_,rfl,_⟩ := h
  exact List.length_ofFn

private theorem decode_bit (a : Option (Val N)) (b v : Bool)
    (hb : b = true ↔ a.map Val.kind = some .bit)
    (hv : v = true ↔ a = some (.bit true)) :
    (if b = true then some v else none) = asBit a := by
  have h : v = decide (a = some (.bit true)) :=
    Bool.eq_iff_iff.mpr (hv.trans decide_eq_true_iff.symm)
  simp only [hb, h]
  rcases a with _ | ((_ | _) | u) <;> simp [asBit, Val.kind]

theorem ports_eq {b : Data m P N} {s : Store (Val N)} {r : Root P N → Bool}
    (hs : execute b = some s) (hr : ∀ q, r q = true ↔ q.Matches s) :
    Readout.ports P (fun q => r (route P N q)) = archive s := by
  funext p
  by_cases hp : p < 2*P
  · simp only [Readout.ports, hp, true_and, route]
    exact decode_bit (s.out p) _ _ (hr (.kind ⟨p,hp⟩ (some .bit)))
      (hr (.value ⟨p,hp⟩ (some (.bit true))))
  · have he : s.out p = none := by
      cases h : s.out p with
      | none => rfl
      | some v => exact (hp ((execute_linear hs).2.2 p v h)).elim
    simp [Readout.ports, hp, archive, he, asBit]

variable (hn : 3 ≤ k+1) (hb : Budget e c) (hd : Depth c d)

def observed (hn : 3 ≤ k+1) (e d m P : Nat) (xs : List Bool) (q : Root P (k+1)) : Bool :=
  (net hn e d m P).eval xs (q.locate (pins hn e d m P))

def reply (hn : 3 ≤ k+1) (e d m P : Nat) (xs : List Bool) (q : IndexExpr.Port) : Bool :=
  observed hn e d m P xs (route P (k+1) q)

include hb hd in
theorem answer_eq (hx : xs.length = MixedInput.inputs m P (k+1))
    (hf : observed hn e d m P xs .flag = true) (q : Root P (k+1)) :
    Packet.answer hn hb hd m q xs = some (observed hn e d m P xs q) := by
  rw [Packet.answer, Packet.RunsAt.bit_eq, Packet.RunsAt.bit_eq]
  exact ite_eq_left ⟨hx, congrArg some hf⟩

private theorem flag_true {α : Type} {a : Option α} {s : α} {f : Bool}
    (hf : f = false ↔ a = none) (hs : a = some s) : f = true := by
  rw [hs] at hf
  cases f <;> simp_all

variable {b : Data m P (k+1)} {s : Store (Val (k+1))}

include hb hd in
private theorem observed_spec (hs : execute b = some s) :
    let r := observed hn e d m P (List.ofFn b.bits)
    r .flag = true ∧ ∀ q, r q = true ↔ q.Matches s := by
  have hf : observed hn e d m P (List.ofFn b.bits) .flag = true :=
    flag_true (MixedUniform.rejects hn hb hd b) hs
  refine ⟨hf, ?_⟩
  intro q
  have h := MixedUniform.answer_data hn hb hd b q true
  have ha := answer_eq hn hb hd (m := m) (P := P) (xs := List.ofFn b.bits) List.length_ofFn hf q
  rw [ha, hs] at h
  simpa only [Option.some.injEq, exists_eq_left', eq_self, true_iff] using h

private theorem bit_kind (a : Option (Val N)) :
    a.map Val.kind = some .bit ↔ ∃ v, a = some (.bit v) := by
  rcases a with _ | (v | u) <;> simp [Val.kind]

include hb hd in
theorem reply_bits (hs : execute b = some s) {p : Nat} (hp : p < 2*P) :
    let r := reply hn e d m P (List.ofFn b.bits)
    (r (.present p) = true ↔ ∃ v, s.out p = some (.bit v)) ∧
    (r (.value p) = true ↔ s.out p = some (.bit true)) := by
  have hr := (observed_spec hn hb hd hs).2
  dsimp only [reply]
  rw [route, dite_eq_left hp, route, dite_eq_left hp]
  exact ⟨(hr (.kind ⟨p,hp⟩ (some .bit))).trans (bit_kind (s.out p)),
    hr (.value ⟨p,hp⟩ (some (.bit true)))⟩

include hb hd in
theorem accepted (hs : execute b = some s) :
    let r := reply hn e d m P (List.ofFn b.bits)
    r .flag = true ∧ Readout.ports P r = archive s := by
  obtain ⟨hf,hr⟩ := observed_spec hn hb hd hs
  exact ⟨hf, ports_eq hs hr⟩

include hb hd in
theorem legal_iff (hx : xs.length = MixedInput.inputs m P (k+1)) (out : Archive) :
    legal m P (k+1) xs out ↔ reply hn e d m P xs .flag = true ∧
      Readout.ports P (reply hn e d m P xs) = out := by
  constructor
  · rintro ⟨_,b,ds,s,rfl,hr,hu,rfl⟩
    exact accepted hn hb hd (b := b) (execute_iff.mpr ⟨ds,hr,hn,hu⟩)
  · rintro ⟨hf,rfl⟩
    have ha := answer_eq hn hb hd hx hf .flag
    obtain ⟨b,ds,s,rfl,hr,hu,_⟩ := (MixedUniform.answer_list hn hb hd m .flag xs _).mp ha
    have hs : execute b = some s := execute_iff.mpr ⟨ds,hr,hn,hu⟩
    exact ⟨hn,b,ds,s,rfl,hr,hu,(accepted hn hb hd hs).2.symm⟩

#print axioms archive_some_iff
#print axioms legal_length
#print axioms ports_eq
#print axioms reply_bits
#print axioms accepted
#print axioms legal_iff

end CCV.MixedHistory
