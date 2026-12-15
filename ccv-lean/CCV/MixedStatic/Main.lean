import CCV.MixedStatic.Exact
import CCV.MixedStatic.Checks

namespace CCV.MixedStatic
open Sharing MixedSchedule MixedClear MixedSeries
open MixedInput (inputs assembled ok)
open MixedBridge (precision SmallInput)
open Encoding.Extra.Mixed (Data)
open Replay (sizeBits)

theorem static_budget : ∃ e, ∀ m P k,
    let L := inputs m P (k+1)
    staticN m P k ≤ (L+2)^e ∧ staticD m P k ≤ 288 * sizeBits L := by
  obtain ⟨e,he⟩ := polynomial
  refine ⟨e,fun m P k => ⟨?_,staticD_log m P k⟩⟩
  exact Nat.le_trans (Nat.le_add_left _ (MixedInput.cost m P (k+1)))
    (Nat.le_trans (Nat.le_add_left _ _) (he m P k))

/-- One graph per shape and stage. Only the correctness assertion assumes
    acceptance. The structural bounds include all internal and padding gates. -/
theorem fraction_graph : ∃ e, ∀ m P k j,
    let C := graph m P k j
    let L := inputs m P (k+1)
    let n := variables P (k+1)
    let B := precision P k
    let out := ports m P k
    C.inputs = L ∧ C.size ≤ (L+2)^e ∧
    (∀ i, i < C.size → C.depth i ≤ 1440 * sizeBits L ^ 2) ∧
    (∀ p, p < n → ∀ F : Field, F.InRange n → ∀ den l, l < B+2 →
      address out p F den l < C.size) ∧
    ∀ b : Data m P (k+1), ok b = true → j ≤ stages P →
      let R := staticSystem P k j (assembled b)
      Inputs (dagTrace C (List.ofFn b.bits)) b.env C.size (totalD m P k) n B out R ∧
      SmallInput n B R ∧
      (∀ hn y, Presents n R (staticTensor hn P j (assembled b) y)) ∧
      ∀ p, p < n → ∀ F : Field, F.InRange n → ∀ den l, l < B+2 →
        C.eval (List.ofFn b.bits) (address out p F den l) = digit B (F.read R p) den l := by
  obtain ⟨e,he⟩ := graph_resources
  refine ⟨e,?_⟩
  intro m P k j C L n B out
  obtain ⟨hi,hs,hd⟩ := he m P k j
  refine ⟨hi,hs,hd,fun _ hp _ hf den _ hl => (graph_pin m j hp hf den hl).2.1,?_⟩
  intro b hb hj R
  have hn := (MixedInput.accepted hb).2.1
  exact ⟨graph_spec hb hj, (static_certify hn hj (assembled b) (fun _ => (0,fun _ => 0))).2,
    fun h y => (static_certify h hj (assembled b) y).1,
    fun _ hp _ hf den _ hl => (graph_bit hb hj hp hf den hl).2.2⟩

#print axioms perm_fraction
#print axioms perm_row
#print axioms query_local
#print axioms static_certify
#print axioms entry_spec
#print axioms static_size
#print axioms static_out
#print axioms static_spec
#print axioms static_all
#print axioms static_budget
#print axioms program_spec
#print axioms graph_built
#print axioms graph_resources
#print axioms graph_pin
#print axioms graph_spec
#print axioms graph_bit
#print axioms graph_noninv
#print axioms graph_inv
#print axioms fraction_graph
#print axioms Checks.input_column
#print axioms Checks.packed
#print axioms Checks.shifted
#print axioms Checks.erased

end CCV.MixedStatic
