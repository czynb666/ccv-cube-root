import CCV.MixedTensor.Tensor
import CCV.MixedTensor.Basis
import CCV.MixedTensor.Blocks
import CCV.MixedTensor.Parents
import CCV.MixedTensor.Inverse

namespace CCV.MixedTensor

open CCV.Spin CCV.Spin.Coordinates CCV.Slots CCV.Slots.Mix CCV.Lift
open CCV.Series (rs rs_congr rs_add)

variable {k L P t i j count : Nat} {hn : 3 ≤ k+1} {r : Rat}
    {y : Nat → Data k} {q : Node (k+1)}

theorem parent_eval (a : Nat → Table L k) (hp : count ≤ P) (ht : t < L) (hj : j < count)
    (f : Mat (k+1) → Rat) (hf : Lin f) :
    rs (L*(P*(k+1))) (fun b => parent P t j f b * flat P count a b) =
      f ((a j).coeff (t+1)) := by
  rw [parent, block_eval _ _ (start_end (Nat.lt_of_lt_of_le hj hp) ht k)]
  refine Eq.trans ?_ (expand f hf _ ((a j).coeff_centered _)).symm
  apply rs_congr; intro c hc
  rw [flat_at a hj hp hc]

theorem convolution_eval (a : Nat → Table L k) (hp : count ≤ P) (ht : t < L)
    (hj : j < count) (hi : i < count) (f : Mat (k+1) → Mat (k+1) → Rat)
    (hl : ∀ V, Lin (fun H => f H V)) (hr : ∀ H, Lin (f H)) :
    rs (L*(P*(k+1))) (fun b => rs (L*(P*(k+1))) (fun e =>
      convolution P t j i f b e * (flat P count a b * flat P count a e))) =
    rs t (fun d => f ((a j).coeff (t-d)) ((a i).coeff (d+1))) := by
  have hs (d : Nat) (_ : d < t) :=
    start_end (Nat.lt_of_lt_of_le hj hp) (show t-d-1 < L by omega) k
  have hu (d : Nat) (hd : d < t) := start_end (Nat.lt_of_lt_of_le hi hp) (Nat.lt_trans hd ht) k
  rw [convolution, pairs_eval _ _ _ _ hs hu]
  apply rs_congr; intro d hd
  refine Eq.trans ?_ (expand₂ f hl hr _ _ ((a j).coeff_centered _) ((a i).coeff_centered _)).symm
  apply rs_congr; intro c hc
  apply rs_congr; intro b hb
  rw [flat_at a hj hp hc, flat_at a hi hp hb, show t-d-1+1 = t-d by omega]

/-- Evaluate an arbitrary proposed table. Only the zero orders of parents
    must agree with the old coordinates; no positive-order equation is assumed. -/
theorem coefficients_eval (hn : 3 ≤ k+1) (r : Rat) (a : Nat → Table L k) (hp : count ≤ P)
    (ht : t < L) (hi : i < count) (href : ∀ j ∈ q.refs, j < count)
    (hz : ∀ j ∈ q.refs, (a j).coeff 0 = decode (y j)) (c : Nat) :
    (coefficients hn r y P t i c (some q)).eval (L*(P*(k+1))) (flat P count a) =
      coord (rhs hn r q a (a i) t) c := by
  cases q with
  | src o => cases o <;> rw [coefficients, eval_source, rhs]
  | un o j =>
    have hj := href j (by simp [Row.refs])
    cases o with
    | lin o =>
      rw [coefficients, eval_linear, rhs]
      exact parent_eval a hp ht hj _ (un_lin hn o c)
    | inv =>
      simp only [coefficients, Slice.eval, Rat.zero_add, rhs, rhs_split, hz j (by simp [Row.refs])]
      congr 1
      · exact parent_eval a hp ht hj _ (kernel_left (decode (y j)) (inv (decode (y j))) c)
      · exact convolution_eval a hp ht hj hi (fun H V => coord (kernel (decode (y j)) H V) c)
          (fun V => kernel_left _ V c) (fun H => kernel_right _ H c)
  | bin o j l =>
    have hj := href j (by simp [Row.refs])
    have hl := href l (by simp [Row.refs])
    rw [coefficients, eval_linear, rhs]
    refine Eq.trans ?_ (bin_split hn o c ((a j).coeff (t+1)) ((a l).coeff (t+1))).symm
    simp only [Rat.add_mul, rs_add]
    congr 1
    · exact parent_eval a hp ht hj _ (bin_left hn o c)
    · exact parent_eval a hp ht hl _ (bin_right hn o c)

#print axioms parent_eval
#print axioms convolution_eval
#print axioms coefficients_eval

end CCV.MixedTensor
