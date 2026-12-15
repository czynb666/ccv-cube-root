import CCV.Encoding.ExtraRouting
import CCV.Encoding.ExtraMixedCodec
import CCV.Encoding.CodecBits

namespace CCV.Encoding.Extra

variable {m k n w N : Nat}

def Tape.assignment (b : Tape m k n) (i : Fin m) : Bool := b.input i.val

theorem Tape.ext {u v : Tape m k n} (hx : ∀ i : Fin m, u.input i.val = v.input i.val)
    (hf : ∀ j, j < n → u.field j = v.field j) : u = v := by
  suffices u.bits = v.bits by cases u; cases v; exact congrArg Tape.mk this
  funext p
  suffices u.env p.val = v.env p.val by simpa [Tape.env, extend] using this
  by_cases hp : p.val < m
  · simpa [Tape.input, hp] using hx ⟨p.val, hp⟩
  let z := p.val - m
  have hz : z < k * n := by unfold z; omega
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro e; simp [e] at hz)
  have hq : z / k < n := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm]; exact hz)
  have ho := Nat.mod_lt z hk
  have he : m + k * (z / k) + z % k = p.val := by
    rw [Nat.add_assoc, Nat.div_add_mod]
    unfold z
    omega
  have eq := congrArg (fun t : Nat => t.testBit (z % k)) (hf _ hq)
  rw [← he, ← testBit_val_var u.env (m + k * (z / k)) ho,
    ← testBit_val_var v.env (m + k * (z / k)) ho]
  exact eq

def Tape.fromList (m k n : Nat) (l : List Bool) : Option (Tape m k n) :=
  if h : l.length = m + k * n then some ⟨fun p => l[p.val]'(by omega)⟩ else none

theorem Tape.fromList_iff {l : List Bool} {b : Tape m k n} :
    Tape.fromList m k n l = some b ↔ l = List.ofFn b.bits := by
  constructor
  · rw [Tape.fromList]
    split
    next h =>
      intro he
      obtain rfl := Option.some.inj he
      apply List.ext_getElem (by simp [h])
      intro i hi hj
      rw [List.getElem_ofFn]
    next => simp
  · rintro rfl
    rw [Tape.fromList, dite_eq_left List.length_ofFn, Option.some.injEq]
    cases b
    apply congrArg Tape.mk
    funext i
    simp

theorem Tape.fromList_none {l : List Bool} :
    Tape.fromList m k n l = none ↔ l.length ≠ m + k * n := by
  unfold Tape.fromList
  split <;> simp_all

namespace Named

variable {b c : Data m w n} {s : Nat} {d : Task m w n}

theorem Reads.fields (h : Reads b d) (g : Reads c d) (j : Nat) (hj : j < 2+w+n+n) :
    b.field j = c.field j := by
  by_cases h0 : j = 0
  · rw [h0, h.1, g.1]
  by_cases h1 : j = 1
  · rw [h1, h.2.1, g.2.1]
  by_cases hs : j < 2+w
  · let i : Fin w := ⟨j-2, by omega⟩
    rw [show j = 2 + i.val by unfold i; simp; omega, h.2.2.1, g.2.2.1]
  by_cases ha : j < 2+w+n
  · let i : Fin n := ⟨j-(2+w), by omega⟩
    rw [show j = left w i.val by unfold left i; simp; omega, (h.2.2.2 i).1, (g.2.2.2 i).1]
  · let i : Fin n := ⟨j-(2+w+n), by omega⟩
    rw [show j = right w n i.val by unfold right i; simp; omega, (h.2.2.2 i).2, (g.2.2.2 i).2]

theorem encode_decode (hd : decode s b = some d) : encode b.assignment d = b := by
  apply Tape.ext _ ((reads_encode _ _).fields (decode_iff.mp hd).1)
  intro i
  simp [encode, input_pack, extend, Tape.assignment]

def parseBits (m w n s : Nat) (l : List Bool) : Option (Task m w n) :=
  (Tape.fromList m (size m w n) (2+w+n+n) l).bind (decode s)

theorem parseBits_iff {l : List Bool} : parseBits m w n s l = some d ↔
    Model.Named.count d.steps ≤ s ∧ ∃ x, l = List.ofFn (encode x d).bits := by
  rw [parseBits, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨b, hb, hd⟩
    exact ⟨(decode_iff.mp hd).2, b.assignment, by rw [encode_decode hd]; exact Tape.fromList_iff.mp hb⟩
  · rintro ⟨hc, x, he⟩
    exact ⟨encode x d, Tape.fromList_iff.mpr he, by rw [decode_encode, ite_eq_left hc]⟩

#print axioms encode_decode
#print axioms parseBits_iff

end Named

namespace Mixed

open Model

variable {b c : Data m n N} {d : Rows n N}

theorem Record.entry_read (f : Nat → Nat) {j : Nat} (hj : j < N+5) :
    (Record.read N f).entry j = f j := by
  rw [Record.entry.eq_def]
  split <;> try rfl
  rw [dite_eq_left (by omega)]
  rfl

theorem Reads.fields (h : Reads b d) (g : Reads c d) (z : Nat) (hz : z < (N+5)*n) :
    b.field z = c.field z := by
  have hp : 0 < N+5 := by omega
  let i : Fin n := ⟨z / (N+5), (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.mul_comm]; exact hz)⟩
  have eq := congrArg (fun r => r.entry (z % (N+5))) ((h i).1.trans (g i).1.symm)
  simp only [record, Record.entry_read _ (Nat.mod_lt z hp), i, Nat.mod_add_div] at eq
  exact eq

theorem encode_decode (hd : decode b = some d) (hc : Covered m d) : encode b.assignment d hc = b := by
  apply Tape.ext _ ((reads_encode _ hc).fields (decode_iff.mp hd).1)
  intro i
  simp [encode, input_pack, extend, Tape.assignment]

def parseBits (m n N : Nat) (l : List Bool) : Option (Rows n N) :=
  (Tape.fromList m (size m n N) ((N+5)*n) l).bind decode

theorem parseBits_iff {l : List Bool} : parseBits m n N l = some d ↔
    3 ≤ N ∧ WellTyped (List.ofFn d) ∧ ∃ x : Fin m → Bool, ∃ h : Covered m d,
      l = List.ofFn (encode x d h).bits := by
  rw [parseBits, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨b, hb, hd⟩
    obtain ⟨hr, hN, hw⟩ := decode_iff.mp hd
    have hc := covered_of_typed (fun i => (hr i).2) hw
    exact ⟨hN, hw, b.assignment, hc, by rw [encode_decode hd]; exact Tape.fromList_iff.mp hb⟩
  · rintro ⟨hN, hw, x, hc, he⟩
    exact ⟨encode x d hc, Tape.fromList_iff.mpr he, by rw [decode_encode, ite_eq_left ⟨hN, hw⟩]⟩

#print axioms encode_decode
#print axioms parseBits_iff

end Mixed

end CCV.Encoding.Extra
