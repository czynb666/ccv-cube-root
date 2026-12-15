import CCV.DraftCursor.Bound
import CCV.DraftCursor.Observe

namespace CCV.DraftCursor
open Picks

/-- The matrix at the output of the fixed DAG is the complete prescribed
    round-robin allocation. `Q` occurs in the input specification only.
    `Bound` charges the whole circuit, including the table lookups, and
    states the resource estimates for 1 ≤ n ≤ m. -/
theorem strict_rankings :
    (∃ f g k r c u, Bound f g k r c u) ∧
    (∀ {m n : Nat} (Q : Fin n → Ranking m), Represents Q (encode Q)) ∧
    ∀ {m n : Nat} (hn : 0 < n) (Q : Fin n → Ranking m) (xs : List Bool), Represents Q xs →
      let R := turns hn Q
      let pick := draft R
      let C := net m n
      C.inputs = xs.length ∧
      (program R).length = rows m ∧ (program R).countP Model.BGate.isCmp = m*m ∧
      ((program R).flatMap Model.BGate.refs).Nodup ∧
      (records R).length = recordBits m ∧
      (∀ p, p < recordBits m → recordPin m n p < C.size ∧
        C.eval xs (recordPin m n p) = Encoding.codeInput (records R) p) ∧
      (∀ p, p < 2*rows m → archivePin m n p < C.size ∧
        C.eval xs (archivePin m n p) = ((execute R).out p).getD false) ∧
      Draft R pick ∧ IsAllocation n (bundle n pick) ∧
      (∀ (i : Fin n) (g : Fin m),
        C.eval xs (pin m n (i.val*m + g.val)) = true ↔ g ∈ bundle n pick i.val) ∧
      ∀ g : Fin m, ∃ i : Fin n, ∀ j : Fin n, owns m n xs j g = true ↔ j = i := by
  refine ⟨bounded, fun Q => represents_encode Q, ?_⟩
  intro m n hn Q xs h R pick C
  have hd : Draft R pick := draft_spec R
  exact ⟨(inputs_eq m n).trans h.1.symm, (program_stats R).1, (program_stats R).2,
    program_linear R, records_length R, fun _ => record_eq hn h, fun _ => archive_eq hn h,
    hd, bundle_isAllocation hn pick hd.bijective, owns_iff hn h, unique_owner hn h⟩

/-- On the ordinary flat binary encoding, each bit says exactly that the
    corresponding agent received the good in one of its scheduled turns. -/
theorem round_robin {m n : Nat} (hn : 0 < n) (Q : Fin n → Ranking m)
    (i : Fin n) (g : Fin m) :
    (net m n).eval (encode Q) (pin m n (i.val*m + g.val)) = true ↔
      ∃ t : Fin m, t.val%n = i.val ∧ draft (turns hn Q) t = g :=
  (prescribed hn (represents_encode Q) (draft_spec _)).2 i g

#print axioms Decoder.output
#print axioms Template.driven
#print axioms records_spec
#print axioms value_spec
#print axioms raw_spec
#print axioms Plan.net_driven
#print axioms Plan.uniform
#print axioms pack_bits
#print axioms recordBits_bound
#print axioms all_depth
#print axioms bounded
#print axioms strict_rankings
#print axioms round_robin

end CCV.DraftCursor
