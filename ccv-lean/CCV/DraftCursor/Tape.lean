import CCV.DraftCursor.Decoder

namespace CCV.DraftCursor
open Picks Encoding Sharing

variable {m n : Nat}

/-- The input is an agent-major table of good IDs, from best to worst.
    It contains neither the inverse permutations nor turn-by-turn copies. -/
def Represents (Q : Fin n → Ranking m) (xs : List Bool) : Prop :=
  xs.length = rankLen m n ∧ ∀ (i : Fin n) (j : Fin m) k, k < width m →
    codeInput xs ((i.val*m + j.val) * width m + k) = ((Q i).item j).val.testBit k

def turns (hn : 0 < n) (Q : Fin n → Ranking m) (t : Fin m) := Q ⟨t.val%n, Nat.mod_lt _ hn⟩

def rankBit (Q : Fin n → Ranking m) (p : Nat) : Bool :=
  let d := p / width m
  if hi : d / m < n then
    if hj : d % m < m then ((Q ⟨d/m,hi⟩).item ⟨d%m,hj⟩).val.testBit (p % width m)
    else false
  else false

def encode (Q : Fin n → Ranking m) := tapeOf (rankLen m n) (rankBit Q)

theorem represents_encode (Q : Fin n → Ranking m) : Represents Q (encode Q) := by
  refine ⟨tapeOf_length .., ?_⟩
  intro i j k hk
  rw [encode, rankLen, tapeOf_bit _ (lane_bound (lane_bound i.isLt j.isLt) hk)]
  obtain ⟨hd, hb⟩ := lane_unpack (i.val*m+j.val) hk
  obtain ⟨hi, hj⟩ := lane_unpack i.val j.isLt
  simp only [rankBit, hd, hb, hi, hj, dite_eq_left i.isLt, dite_eq_left j.isLt]

theorem Represents.reads {Q : Fin n → Ranking m} {xs : List Bool} (h : Represents Q xs)
    (hn : 0 < n) : Reads n (turns hn Q) (codeInput xs) :=
  fun t j k hk => h.2 ⟨t.val%n,Nat.mod_lt _ hn⟩ j k hk

theorem addr_lt (hn : 0 < n) (t j : Fin m) {k : Nat} (hk : k < width m) :
    addr m n t.val j.val k < rankLen m n := lane_bound (lane_bound (Nat.mod_lt _ hn) j.isLt) hk

/-- Specification tapes used in the splice proof, not extra graph inputs. -/
def loads (m : Nat) := tapeOf (m+m) (inputs m)
def records (r : Fin m → Ranking m) := description r ++ loads m
def history (r : Fin m → Ranking m) := tapeOf (2*rows m) (fun p => ((execute r).out p).getD false)

theorem loads_eq (m : Nat) : codeInput (loads m) = inputs m := by
  funext i
  by_cases hi : i < m+m
  · exact tapeOf_bit (inputs m) hi
  · have ht : (loads m).length ≤ i := by rw [loads, tapeOf_length]; omega
    simp [codeInput, List.getElem?_eq_none ht, inputs, show ¬i < m by omega]

theorem desc_length (r : Fin m → Ranking m) : (description r).length = descLen m := by
  rw [encodeBits_length (description_eq r), (program_stats r).1]; rfl

theorem records_bit (r : Fin m → Ranking m) (p : Nat) :
    codeInput (records r) p =
      if p < descLen m then codeInput (description r) p else inputs m (p-descLen m) := by
  rw [records, ← desc_length r, codeInput]
  split
  · rw [List.getElem?_append_left ‹_›]; rfl
  · rw [List.getElem?_append_right (Nat.le_of_not_lt ‹_›)]
    exact congrFun (loads_eq m) _

theorem with_history (hn : 0 < n) {r : Fin m → Ranking m} {xs : List Bool}
    (len : xs.length = rankLen m n) (hx : Reads n r (codeInput xs)) :
    Reads n r (codeInput (xs ++ history r)) ∧ Archive n r (codeInput (xs ++ history r)) := by
  constructor
  · intro t j k hk
    have h : addr m n t.val j.val k < xs.length := len.symm ▸ addr_lt hn t j hk
    rw [codeInput, List.getElem?_append_left h]
    exact hx t j k hk
  · intro p hp
    rw [codeInput, List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left]
    exact tapeOf_bit (fun j => ((execute r).out j).getD false) hp

#print axioms represents_encode
#print axioms Represents.reads
#print axioms records_bit
#print axioms with_history

end CCV.DraftCursor
