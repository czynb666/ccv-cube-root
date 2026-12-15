import CCV.DraftCursor.Core
import CCV.DraftCursor.Back

namespace CCV.DraftCursor
open Picks Encoding Replay
open NamedGraph (splice splice_spec old_eval old_depth)

def last (m n : Nat) : Decoder :=
  ⟨Back.matrix, m, n, rankLen m n + 2*rows m, n*m⟩

/-- The original ranking prefix is still available in the joined graph.
    Only the suffix of the decoder's input bank reads comparison results. -/
def feed (m n j : Nat) := if j < rankLen m n then j else value m n (j-rankLen m n)
def raw (m n : Nat) := splice (body m n) (last m n).net (feed m n)
def answer (m n p : Nat) := (body m n).size + (last m n).pin p
def limit (m : Nat) := bodyD m + 1 + delay m

def net (m n : Nat) := BooleanGraph.bounded (raw m n) (limit m)
def pin (m n p : Nat) := BooleanGraph.pin (raw m n) (limit m) (answer m n p)
def owns (m n : Nat) (xs : List Bool) (i : Fin n) (g : Fin m) :=
  (net m n).eval xs (pin m n (i.val*m + g.val))

variable {m n : Nat}

theorem feed_lt (m n j : Nat) (hj : j < (last m n).net.inputs) :
    feed m n j < (body m n).size := by
  change j < rankLen m n + 2 * rows m at hj
  rw [feed]
  split
  · next h => exact Nat.lt_of_lt_of_le ((first m n).input_spec [] h).1 (Nat.le_add_right ..)
  · exact Nat.add_lt_add_left (port_bound (m := m) (p := j-rankLen m n) (by omega)).1 _

theorem feed_spec (hn : 0 < n) {xs : List Bool} (len : xs.length = rankLen m n)
    {r : Fin m → Ranking m} (hx : Reads n r (codeInput xs))
    (j : Nat) (hj : j < (last m n).net.inputs) :
    feed m n j < (body m n).size ∧ (body m n).depth (feed m n j) ≤ bodyD m ∧
      (body m n).eval xs (feed m n j) = codeInput (xs ++ history r) j := by
  refine ⟨feed_lt m n j hj, ?_⟩
  change j < rankLen m n + 2 * rows m at hj
  rw [feed]
  split
  · next h =>
      obtain ⟨hl,hd,he⟩ := (first m n).input_spec xs h
      rw [body, old_depth _ _ hl, old_eval _ _ _ hl, hd, he, codeInput, codeInput,
        List.getElem?_append_left (by omega)]
      exact ⟨Nat.zero_le _, rfl⟩
  · have hp : j - rankLen m n < 2 * rows m := by omega
    obtain ⟨_,hd,he⟩ := value_spec hn len hx hp
    refine ⟨hd,he.trans ?_⟩
    rw [codeInput, List.getElem?_append_right (by omega), len]
    exact (tapeOf_bit (fun p => ((execute r).out p).getD false) hp).symm

theorem raw_spec (hn : 0 < n) {xs : List Bool} (len : xs.length = rankLen m n)
    {r : Fin m → Ranking m} (hx : Reads n r (codeInput xs)) (i : Fin n) (g : Fin m) :
    let q := answer m n (i.val*m + g.val)
    q < (raw m n).size ∧ (raw m n).depth q ≤ limit m ∧
      ((raw m n).eval xs q = true ↔ g ∈ allocation n r i.val) := by
  have hy : (xs ++ history r).length ≤ (last m n).inputs := by
    rw [List.length_append, len, history, tapeOf_length]
    exact Nat.le_refl _
  obtain ⟨hl,hd,he⟩ := (last m n).output hy (Sharing.lane_bound i.isLt g.isLt)
  have hs := splice_spec (a := body m n) (b := (last m n).net) (pins := feed m n)
    (k := bodyD m) xs (xs ++ history r) (feed_spec hn len hx) hl
  obtain ⟨hr,ha⟩ := with_history hn len hx
  refine ⟨Nat.add_lt_add_left hl _, Nat.le_trans hs.1 (Nat.add_le_add_left hd _), ?_⟩
  dsimp only [raw, answer]
  rw [hs.2]
  exact he.trans (Back.correct hn r hr ha i g)

theorem inputs_eq (m n : Nat) : (net m n).inputs = rankLen m n := rfl

theorem pin_lt {p : Nat} (hp : p < n*m) : pin m n p < (net m n).size := by
  have h : answer m n p < (raw m n).size := Nat.add_lt_add_left ((last m n).pin_lt hp) _
  exact Sharing.lane_bound (Nat.lt_succ_self (BooleanGraph.height (raw m n) (limit m))) h

theorem owns_iff (hn : 0 < n) {Q : Fin n → Ranking m} {xs : List Bool} (h : Represents Q xs)
    (i : Fin n) (g : Fin m) :
    owns m n xs i g = true ↔ g ∈ bundle n (draft (turns hn Q)) i.val := by
  obtain ⟨hl,hd,he⟩ := raw_spec hn h.1 (h.reads hn) i g
  rw [owns, net, pin, (BooleanGraph.pin_spec _ hl hd).2 xs, he, allocation, picks_eq_draft]

/-- Independent serial semantics: the equality holds for any choice sequence
    satisfying first-remaining at all m turns, including the partial round. -/
theorem prescribed (hn : 0 < n) {Q : Fin n → Ranking m} {xs : List Bool} (h : Represents Q xs)
    {pick : Fin m → Fin m} (hd : Draft (turns hn Q) pick) :
    IsAllocation n (bundle n pick) ∧ ∀ (i : Fin n) (g : Fin m),
      owns m n xs i g = true ↔ ∃ t : Fin m, t.val%n = i.val ∧ pick t = g := by
  refine ⟨bundle_isAllocation hn pick hd.bijective, ?_⟩
  intro i g
  rw [owns_iff hn h, ← hd.unique (draft_spec _), mem_bundle_iff hn]

#print axioms feed_spec
#print axioms raw_spec
#print axioms pin_lt
#print axioms owns_iff
#print axioms prescribed

end CCV.DraftCursor
