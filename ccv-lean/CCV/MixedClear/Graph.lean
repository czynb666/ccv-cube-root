import CCV.MixedClear.Compile
import CCV.MixedClear.Cost

namespace CCV.MixedClear
open Sharing Series MixedSeries MixedBridge

def program (m n b : Nat) := runB m n b (pins n b)
def graph (m n b : Nat) := fromInputs (inputN n b) (program m n b)
def outputs (m n b : Nat) := (program m n b (inputN n b)).out

variable {m n b : Nat} {R : System Fraction} {F : System Rat}

private theorem from_tape (h : SmallInput n b R) (hr : Presents n R F)
    (hf : MixedDag.Bounds m n (bits n b) (integer m n R)) :
    Mantissa.Built (inputsDag (inputN n b)) (program m n b) (runN n b) ∧
    Answer (graph m n b) (tape n b R) (runD n b) m n b (outputs m n b) R := by
  have hp := tape_inputs h hr (inputs_rep (inputN n b) (program m n b) (tape n b R))
  have hs := run_spec_of_bounds h hp hf
  rw [Nat.zero_add] at hs
  exact compile_answer (C := inputsDag (inputN n b)) (f := program m n b) (xs := tape n b R) hs

theorem graph_correct (h : SmallInput n b R) (hr : Presents n R F) (ho : Ordered m n F) :
    Answer (graph m n b) (tape n b R) (runD n b) m n b (outputs m n b) R :=
  (from_tape h hr (MixedBridge.fits h hr ho)).2

private def blank : System Fraction :=
  ⟨fun _ => ⟨0,1⟩, fun _ _ => ⟨0,1⟩, fun _ _ _ => ⟨0,1⟩⟩

private theorem blank_bounds (m n H : Nat) : MixedDag.Bounds m n H (integer m n blank) := by
  have hz (k : Nat) : isum k (fun _ => 0) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [isum, ih, Int.add_zero]
  constructor
  · constructor <;> intros <;> simp [MixedDag.SmallVec, integer, blank, MixedSeries.clear]
  · intro r _ i _
    simp [iterate, step, solveLinear, product, integer, blank, MixedSeries.clear, hz]

/-- Shape-only safety and address facts. The witness is local to the proof;
    it works even when `m = 0` and there is no ordered rational system. -/
theorem graph_built (m n b : Nat) :
    Mantissa.Built (inputsDag (inputN n b)) (program m n b) (runN n b) ∧
    DivBus (graph m n b) (width n b) (runD n b) (outputs m n b).1 ∧
    ∀ i, i < n → DivBus (graph m n b) (width n b) (runD n b) ((outputs m n b).2 i) := by
  have ha : ShortEntry b ⟨0,1⟩ := ⟨Nat.zero_le _,Nat.two_pow_pos _⟩
  have h : SmallInput n b blank := ⟨fun _ _ => ha, fun _ _ _ _ => ha, fun _ _ _ _ _ _ => ha⟩
  have hr : Presents n blank ⟨fun _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩ := by
    have h0 : Represents ⟨0,1⟩ 0 := ⟨Nat.zero_lt_one, by simp⟩
    exact ⟨fun _ _ => h0, fun _ _ _ _ => h0, fun _ _ _ _ _ _ => h0⟩
  obtain ⟨hb,ho⟩ := from_tape h hr (blank_bounds m n _)
  exact ⟨hb,ho.den,fun i hi => (ho.vec i hi).bus⟩

theorem graph_size (m n b : Nat) :
    (graph m n b).inputs = inputN n b ∧ (graph m n b).size = inputN n b + runN n b :=
  ⟨rfl,(graph_built m n b).1.size⟩

theorem graph_poly (M : Nat → Nat) {N B : Nat → Nat} (hn : Poly N) (hb : Poly B) :
    Poly (fun i => (graph (M i) (N i) (B i)).size) := by
  simp only [(graph_size _ _ _).2]
  exact (inputN_poly hn hb).add (runN_poly hn hb)

theorem graph_polynomial : ∃ k, ∀ m n b, (graph m n b).size ≤ (n+b+2)^k := by
  obtain ⟨k,hk⟩ := gate_polynomial
  exact ⟨k, fun m n b => Nat.le_trans (Nat.le_of_eq (graph_size m n b).2) (hk n b)⟩

#print axioms graph_correct
#print axioms graph_built
#print axioms graph_size
#print axioms graph_polynomial

end CCV.MixedClear
