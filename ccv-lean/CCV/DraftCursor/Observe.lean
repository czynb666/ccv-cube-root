import CCV.DraftCursor.Length
import CCV.DraftCursor.Allocation

namespace CCV.DraftCursor
open Picks Replay Encoding
open NamedGraph (old_eval old_depth)

variable {m n : Nat} {Q : Fin n → Ranking m} {xs : List Bool}

/-- These are intermediate gates of the very same layered DAG. Observing
    them is not necessary to evaluate any of its allocation outputs. -/
def recordPin (m n p : Nat) := BooleanGraph.pin (raw m n) (limit m) ((first m n).pin p)
def archivePin (m n p : Nat) := BooleanGraph.pin (raw m n) (limit m) (value m n p)

private theorem kept {j : Nat} (hj : j < (body m n).size) (hd : (body m n).depth j ≤ bodyD m) :
    let q := BooleanGraph.pin (raw m n) (limit m) j
    q < (net m n).size ∧ ∀ xs, (net m n).eval xs q = (body m n).eval xs j := by
  have ht : j < (raw m n).size := Nat.lt_of_lt_of_le hj (Nat.le_add_right ..)
  have hd' : (raw m n).depth j ≤ limit m := by
    rw [raw, old_depth _ _ hj, limit]
    exact Nat.le_trans hd (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right ..))
  obtain ⟨hlt,hv⟩ := BooleanGraph.pin_spec _ ht hd'
  exact ⟨hlt, fun xs => (hv xs).trans (old_eval _ _ xs hj)⟩

theorem record_eq (hn : 0 < n) (h : Represents Q xs) {p : Nat} (hp : p < recordBits m) :
    recordPin m n p < (net m n).size ∧
      (net m n).eval xs (recordPin m n p) = codeInput (records (turns hn Q)) p := by
  obtain ⟨hl,hd,he⟩ := records_spec hn h.1 (h.reads hn) p (by rw [core_inputs]; exact hp)
  have hu : (first m n).pin p < (body m n).size := Nat.lt_of_lt_of_le hl (Nat.le_add_right ..)
  have hd' : (body m n).depth ((first m n).pin p) ≤ bodyD m := by
    rw [body, old_depth _ _ hl, bodyD]
    exact Nat.le_trans hd (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right ..))
  obtain ⟨hlt,hv⟩ := kept hu hd'
  exact ⟨hlt,(hv xs).trans ((old_eval _ _ xs hl).trans he)⟩

theorem archive_eq (hn : 0 < n) (h : Represents Q xs) {p : Nat} (hp : p < 2*rows m) :
    archivePin m n p < (net m n).size ∧
      (net m n).eval xs (archivePin m n p) = ((execute (turns hn Q)).out p).getD false := by
  obtain ⟨hl,hd,he⟩ := value_spec hn h.1 (h.reads hn) hp
  obtain ⟨hlt,hv⟩ := kept hl hd
  exact ⟨hlt,(hv xs).trans he⟩

theorem unique_owner (hn : 0 < n) (h : Represents Q xs) (g : Fin m) :
    ∃ i : Fin n, ∀ j : Fin n, owns m n xs j g = true ↔ j = i := by
  have ha := bundle_isAllocation hn _ (draft_spec (turns hn Q)).bijective
  obtain ⟨i,hi,he⟩ := ha.2 g
  refine ⟨⟨i,hi⟩, fun j => ?_⟩
  rw [owns_iff hn h, he, Fin.ext_iff]

#print axioms record_eq
#print axioms archive_eq
#print axioms unique_owner

end CCV.DraftCursor
