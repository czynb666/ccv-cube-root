import CCV.Headers

namespace CCV.Networks
open Model Encoding

/-- The record-width choice is independent of the contents. For every
    successful execution it fits all operands, including repeated loads. -/
theorem boolean {gs : List BGate} {s : Store Bool} {cap : Nat} {ext : List Bool}
    (h : bRun (codeInput ext) gs = some s) (hx : Inputs ext.length gs) (hc : gs.countP BGate.isCmp ≤ cap) :
    let w := payloadWidth gs.length ext.length
    ∃ desc, encodeBits w gs = some desc ∧ BooleanUniform.solve w gs.length cap desc ext = some s.out ∧
      ∀ i, i < 2*gs.length →
        let read := LayerCursor.Packed.reply BooleanUniform.complete w gs.length ext.length cap (desc ++ ext)
        read (.present i) = (s.out i).isSome ∧ read (.value i) = (s.out i).getD false := by
  intro w
  obtain ⟨desc,he,_⟩ := encode_accepted h hx hc (Nat.le_refl w)
  have hd := decodeBits_encodeBits he
  exact ⟨desc,he,(BooleanUniform.solve_iff ..).mpr ⟨gs,hd,hx,hc,s,h,rfl⟩,
    (LayerCursor.Packed.outputs BooleanUniform.complete hd hx hc h).2.2⟩

theorem named {m w n cap : Nat} (x : Fin m → Bool) (a : Extra.Named.Task m w n)
    (hc : Named.count a.steps ≤ cap) :
    NamedCursor.Packet.decideTape m w n cap (List.ofFn (Extra.Named.encode x a).bits) =
      some (a.state (Extra.extend x) a.time.val a.wire) := by
  refine (NamedCursor.Packet.decideTape_iff ..).mpr
    ⟨Extra.Named.encode x a,a,rfl,Extra.Named.reads_encode x a,hc,?_⟩
  rw [Extra.Named.encode,Extra.input_pack]

open MixedRoots (Root)
open Extra.Mixed (Data Rows execute)
open FullGraph (Budget Depth)
open FullGraph.Packet (answer)

variable {m P k N e c d : Nat} (hn : 3 ≤ k+1) (hb : Budget e c) (hd : Depth c d)

/-- Logical interpretation of the one-hot queries. The outer `none` is
    rejection. A valid but absent port is `some none`. -/
def lookup (read : Root P N → Option Bool) (i : Fin (2*P)) : Option (Option (Val N)) :=
  if read .flag = some true then
    (MixedOut.labels N).find? fun x => (read (.value i x)).getD false
  else none

private theorem lookup_eq {read : Root P N → Option Bool} {s : Option (Store (Val N))}
    (h : ∀ q, read q = some true ↔ ∃ y, s = some y ∧ q.Matches y) (i : Fin (2*P)) :
    lookup read i = s.map (fun y => y.out i) := by
  cases s with
  | none => simp [lookup,h]
  | some u =>
    have hf := (h .flag).mpr ⟨u,rfl,trivial⟩
    have test (x : Option (Val N)) : (read (.value i x)).getD false = true ↔ u.out i = x := by
      have hu := h (.value i x)
      simp only [Option.some.injEq,exists_eq_left',MixedRoots.Root.Matches] at hu
      rw [← hu]
      cases read (.value i x) <;> simp
    have hm (x : Option (Val N)) : x ∈ MixedOut.labels N := by
      rcases x with _ | ((_ | _) | (_ | j | _)) <;> simp [MixedOut.labels]
    rw [lookup,ite_eq_left hf,Option.map_some]
    cases he : (MixedOut.labels N).find? (fun x => (read (.value i x)).getD false) with
    | none => exact False.elim (List.find?_eq_none.mp he _ (hm (u.out i)) ((test _).mpr rfl))
    | some x =>
      have hx := List.find?_some he
      exact congrArg some ((test x).mp hx).symm

def query (m : Nat) (i : Fin (2*P)) (xs : List Bool) :=
  lookup (fun q => answer hn hb hd m q xs) i

theorem query_data (b : Data m P (k+1)) (i : Fin (2*P)) :
    query hn hb hd m i (List.ofFn b.bits) = (execute b).map (fun y => y.out i) :=
  lookup_eq (FullGraph.Packet.answer_iff hn hb hd b) i

theorem query_list (m : Nat) (i : Fin (2*P)) (xs : List Bool) :
    query hn hb hd m i xs = (MixedInput.evaluate m P (k+1) xs).map (fun out => out i) := by
  rw [MixedInput.evaluate]
  cases he : Extra.Tape.fromList m (Extra.Mixed.size m P (k+1)) (((k+1)+5)*P) xs with
  | none =>
    have h := MixedUniform.wrong_length hn hb hd (P := P) (m := m) .flag (Extra.Tape.fromList_none.mp he)
    rw [query,lookup,h,ite_eq_right (by decide)]; rfl
  | some b =>
    obtain rfl := Extra.Tape.fromList_iff.mp he
    rw [query_data,Option.bind_some,MixedInput.answers_eq,Option.map_map]
    rfl

theorem mixed {ds : Rows P (k+1)} (x : Fin m → Bool) (hx : ∀ i, Extra.Mixed.InputOK m (ds i))
    (hw : WellTyped (List.ofFn ds)) :
    let b := Extra.Mixed.encode x ds (Extra.Mixed.covered_of_typed hx hw)
    ∀ i : Fin (2*P), query hn hb hd m i (List.ofFn b.bits) =
      (Model.run (Extra.extend x) (List.ofFn ds)).map (fun y => y.out i) := by
  intro b i
  rw [query_data,show execute b = _ from Extra.Mixed.execute_encode x (Extra.Mixed.covered_of_typed hx hw) hn]

#print axioms boolean
#print axioms named
#print axioms query_list
#print axioms mixed

end CCV.Networks
