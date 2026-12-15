import CCV.DraftCursor.Tape
import CCV.DraftCursor.Front
import CCV.BooleanUniform

namespace CCV.DraftCursor
open Replay Picks Encoding SeriesDag
open NamedGraph (splice splice_spec)

def first (m n : Nat) : Decoder :=
  ⟨Front.matrix, m, n, rankLen m n, descLen m + (m+m)⟩

def core (m : Nat) := Encoded.graph (fieldWidth m) (rows m) (m+m) (m*m)
def port (m : Nat) := Encoded.valuePin (fieldWidth m) (rows m) (m+m) (m*m)
def coreD (m : Nat) := Encoded.depthBound (fieldWidth m) (rows m) (m+m) (m*m)
def body (m n : Nat) := splice (first m n).net (core m) (first m n).pin
def bodyD (m : Nat) := delay m + 1 + coreD m
def value (m n p : Nat) := (first m n).net.size + port m p

variable {m n : Nat}

theorem core_inputs (m : Nat) : (core m).inputs = descLen m + (m+m) :=
  (Encoded.graph_size (fieldWidth m) (rows m) (m+m) (m*m)).1

theorem port_bound {p : Nat} (hp : p < 2*rows m) :
    port m p < (core m).size ∧ (core m).depth (port m p) ≤ coreD m := by
  have h := (Encoded.graph_outputs (fieldWidth m) (rows m) (m+m) (m*m)).2.2 p hp
  rw [Encoded.values_eq] at h
  exact h

theorem program_ok (r : Fin m → Ranking m) :
    Inputs (loads m).length (program r) ∧
    Model.bRun (codeInput (loads m)) (program r) = some (execute r) := by
  constructor
  · rw [loads, tapeOf_length]
    exact fun i _ h => program_inputs_lt r (List.mem_iff_getElem?.mpr ⟨i,h⟩)
  · rw [loads_eq]; exact execute_eq r

/-- Transfer the Boolean comparison theorem back to its source value gates.
    A single final layering below will cover both transformations as well. -/
theorem port_eval (r : Fin m → Ranking m) {p : Nat} (hp : p < 2*rows m) :
    (core m).eval (records r) (port m p) = ((execute r).out p).getD false := by
  obtain ⟨hx,hr⟩ := program_ok r
  have h := ((BooleanUniform.comparisons.2 (fieldWidth m) (rows m) (m*m)
    (description r) (loads m) (program r) (execute r) (description_decode r) hx
    (Nat.le_of_eq (program_stats r).2) hr).2 p hp).2
  have he := (LayerCursor.Readout.visible (fieldWidth m) (loads m).length (m*m)
    (n := rows m) (q := .value p) hp).2 (records r)
  have ans := he.symm.trans h
  rw [show (loads m).length = m+m from tapeOf_length ..] at ans
  exact ans

theorem contact_lt (m n j : Nat) (hj : j < (core m).inputs) :
    (first m n).pin j < (first m n).net.size :=
  (first m n).pin_lt (by rw [core_inputs] at hj; exact hj)

theorem records_spec (hn : 0 < n) {xs : List Bool} (len : xs.length = rankLen m n)
    {r : Fin m → Ranking m} (hx : Reads n r (codeInput xs)) (j : Nat) (hj : j < (core m).inputs) :
    let a := first m n
    a.pin j < a.net.size ∧ a.net.depth (a.pin j) ≤ delay m ∧
      a.net.eval xs (a.pin j) = codeInput (records r) j := by
  rw [core_inputs] at hj
  obtain ⟨lt,dep,h⟩ := (first m n).output (Nat.le_of_eq len) hj
  refine ⟨lt, dep, Bool.eq_iff_iff.mpr ?_⟩
  rw [records_bit]
  exact h.trans (Front.correct hn r hx hj)

theorem value_spec (hn : 0 < n) {xs : List Bool} (len : xs.length = rankLen m n)
    {r : Fin m → Ranking m} (hx : Reads n r (codeInput xs)) {p : Nat} (hp : p < 2*rows m) :
    value m n p < (body m n).size ∧ (body m n).depth (value m n p) ≤ bodyD m ∧
      (body m n).eval xs (value m n p) = ((execute r).out p).getD false := by
  obtain ⟨hl, hd⟩ := port_bound hp
  have hs := splice_spec (a := (first m n).net) (b := core m) (pins := (first m n).pin)
    (k := delay m) xs (records r) (records_spec hn len hx) hl
  exact ⟨Nat.add_lt_add_left hl _, Nat.le_trans hs.1 (Nat.add_le_add_left hd _),
    hs.2.trans (port_eval r hp)⟩

#print axioms port_eval
#print axioms records_spec
#print axioms value_spec

end CCV.DraftCursor
