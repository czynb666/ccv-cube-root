import CCV.MixedDag.Tape
import CCV.MixedDag.Cost

namespace CCV.MixedDag
open Sharing Series SeriesDag MixedSeries

variable {m n H i j : Nat} {F : System Int}

private def zeros : System Int := ⟨fun _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩

private theorem times_zero (a : IVec) (n : Nat) : isum n (fun j => a j * zeros.u j) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [isum, ih, show zeros.u n = 0 from rfl, Int.mul_zero, Int.add_zero]

private theorem zeros_bounds (m n H : Nat) : Bounds m n H zeros := by
  refine ⟨⟨fun _ _ => Nat.zero_le _, fun _ _ _ _ => Nat.zero_le _,
    fun _ _ _ _ _ _ => Nat.zero_le _⟩, ?_⟩
  intro r _ i _
  simp only [iterate, step, solveLinear, product, times_zero, ite_self]
  exact Nat.zero_le _

/-- A single zero tape witnesses all purely structural assertions. -/
theorem graph_built (m n H : Nat) :
    Mantissa.Built (inputsDag (inputBits n H)) (program m n H) (solveN n H) ∧
    ∀ i, i < n → DivBus (graph m n H) (H+2) (solveD n H) (outputs m n H i) := by
  obtain ⟨hb,ho⟩ := tape_correct (zeros_bounds m n H)
  exact ⟨hb, fun i hi => (ho i hi).bus⟩

theorem graph_size (m n H : Nat) :
    (graph m n H).inputs = inputBits n H ∧ (graph m n H).size = inputBits n H + solveN n H :=
  ⟨rfl, (graph_built m n H).1.size⟩

theorem graph_depth (m H : Nat) (hi : i < n) :
    DivBus (graph m n H) (H+2) (depthConst * rounds (n+H+2)^4) (outputs m n H i) := by
  intro j hj
  have h := (graph_built m n H).2 i hi j hj
  exact ⟨h.1, Nat.le_trans h.2 (solveD_log4 n H)⟩

theorem graph_eval (h : Bounds m n H F) (hi : i < n) :
    signedAt (graph m n H) (tape n H F) (H+2) (outputs m n H i) = solve m n F i :=
  ((tape_correct h).2 i hi).value

theorem inputBits_poly {n H : Nat → Nat} (hn : Poly n) (hh : Poly H) :
    Poly (fun i => inputBits (n i) (H i)) :=
  ((hn.add (hn.mul hn)).add ((hn.mul hn).mul hn)).mul (hh.add (Poly.const 2))

theorem graph_poly (m : Nat → Nat) {n H : Nat → Nat} (hn : Poly n) (hh : Poly H) :
    Poly (fun i => (graph (m i) (n i) (H i)).size) := by
  simp only [(graph_size _ _ _).2]
  exact (inputBits_poly hn hh).add (solveN_poly hn hh)

private theorem peak (f : Nat → Nat) (l : Nat) : ∃ i, i ≤ l ∧ ∀ j, j ≤ l → f j ≤ f i := by
  induction l with
  | zero => exact ⟨0,Nat.le_refl _,fun _ hj => Nat.le_of_eq (congrArg f (Nat.eq_zero_of_le_zero hj))⟩
  | succ l ih =>
    obtain ⟨i,hi,h⟩ := ih
    by_cases e : f i ≤ f (l+1)
    · refine ⟨l+1,Nat.le_refl _,?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact Nat.le_refl _
      · exact Nat.le_trans (h j (Nat.le_of_lt_succ hlt)) e
    · refine ⟨i,Nat.le_succ_of_le hi,?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact Nat.le_of_lt (Nat.lt_of_not_le e)
      · exact h j (Nat.le_of_lt_succ hlt)

/-- Take a maximum only in the size proof, over the diagonal `n+H = s`.
    This extracts one exponent for all shapes without constructing advice. -/
theorem graph_polynomial : ∃ k, ∀ m n H, (graph m n H).size ≤ (n+H+2)^k := by
  let count := fun s j => inputBits j (s-j) + solveN j (s-j)
  let a := fun s => (peak (count s) s).choose
  have ha : Poly a := Poly.param.of_le (fun s => (peak (count s) s).choose_spec.1)
  have hb := Poly.param.sub a
  obtain ⟨k,hk⟩ := (inputBits_poly ha hb).add (solveN_poly ha hb)
  refine ⟨k,fun m n H => ?_⟩
  have h := (peak (count (n+H)) (n+H)).choose_spec.2 n (Nat.le_add_right _ _)
  have he := Nat.le_trans h (hk (n+H))
  rw [(graph_size m n H).2]
  simpa only [count, Nat.add_sub_cancel_left] using he

#print axioms graph_built
#print axioms graph_size
#print axioms graph_depth
#print axioms graph_eval
#print axioms graph_polynomial

end CCV.MixedDag
