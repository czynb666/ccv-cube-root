import CCV.MixedInvRoute.Bank
import CCV.MixedOut.Concrete

namespace CCV.MixedInvRoute
open Sharing MixedSchedule MixedSeries
open MixedBridge (realTape precision)
open MixedInput (assembled inputs ok)
open MixedClear (Inputs Port)
open MixedOut.Standalone (arity cables pins suffix suffix_le)
open Encoding.Extra.Mixed (Data)
open Replay (sizeBits)

variable {m P k n j : Nat} {v : Trace}

/-- The same two-segment input convention as the standalone readout.
    Here the suffix is the old tape, not a table of coefficients. -/
theorem pin_wires {b : Data m P n} {f : Tape P n}
    (h : Rep v (inputEnv (pins b f)) (arity m P n) 0 (arity m P n) id Words.Expr.var) :
    Rep v b.env (arity m P n) 0 (inputs m P n) id Words.Expr.var ∧
      (0 < P → Route.TapeWires v b.env (arity m P n) 0 f (cables m P n)) := by
  constructor
  · intro i hi
    have hu := h i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
    refine ⟨hu.lt,hu.eval.trans ?_,hu.depth⟩
    change inputEnv (pins b f) i = b.env i
    rw [← MixedInput.input_eq, pins, inputEnv, List.getElem?_append_left
      (by rw [Bounds.input_length]; exact hi)]
    rfl
  · intro hp i
    have hP := Nat.ne_of_gt hp
    have hl : inputs m P n + i.val < arity m P n := by
      rw [arity, suffix, ite_eq_right hP]
      exact Nat.add_lt_add_left i.isLt _
    have hu := h _ hl
    refine ⟨hu.lt,hu.eval.trans ?_,hu.depth⟩
    change inputEnv (pins b f) (inputs m P n + i.val) = f i
    rw [pins, ite_eq_right hP, inputEnv, List.getElem?_append_right
      (by rw [Bounds.input_length]; omega), Bounds.input_length, Nat.add_sub_cancel_left]
    simp [i.isLt]

def program (m P k : Nat) : Build (System Port) :=
  seqB (MixedInput.frontB m P (k+1) id) fun panel => invB m P k id panel (cables m P (k+1))

def programN (m P k : Nat) := MixedInput.cost m P (k+1) + invN m P k
def programD (m P k : Nat) := MixedInput.latency m P (k+1) + invD m P k
def graph (m P k : Nat) := fromInputs (arity m P (k+1)) (program m P k)
def graphPorts (m P k : Nat) := invPorts m P k (arity m P (k+1) + MixedInput.cost m P (k+1))

theorem program_size (m P k s : Nat) : (program m P k s).size = programN m P k := by
  simp only [program, seqB, inv_size]
  rfl

theorem program_out (m P k : Nat) : (program m P k (arity m P (k+1))).out = graphPorts m P k := by
  simp only [program, seqB, inv_out]
  rfl

theorem graph_size (m P k : Nat) : (graph m P k).size = arity m P (k+1) + programN m P k :=
  congrArg (arity m P (k+1) + ·) (program_size m P k _)

variable {b : Data m P (k+1)}

theorem program_spec (hn : 3 ≤ k+1) (ha : ok b = true) (hj : j ≤ stages P)
    (h : Rep v (inputEnv (pins b (realTape hn b j))) (arity m P (k+1)) 0
      (arity m P (k+1)) id Words.Expr.var) :
    Spec v (arity m P (k+1)) (program m P k) (programN m P k) (fun out =>
      Inputs v b.env (arity m P (k+1)+programN m P k) (programD m P k) (variables P (k+1))
        (precision P k) out (invSystem P k j (assembled b) (realTape hn b j))) := by
  obtain ⟨hr,hf⟩ := pin_wires (b := b) (f := realTape hn b j) h
  have front := MixedInput.front_spec (b := b) hr
  rw [Nat.zero_add] at front
  rw [programN, ← Nat.add_assoc (arity m P (k+1))]
  refine Spec.seq front ?_
  intro panel hp
  exact inv_spec_if hn ha hj (hr.mono (Nat.le_add_right ..) (Nat.zero_le _)) hp
    (fun hP => (hf hP).mono (Nat.le_add_right ..) (Nat.zero_le _))

theorem graph_spec (hn : 3 ≤ k+1) (ha : ok b = true) (hj : j ≤ stages P) :
    let G := graph m P k
    let s := arity m P (k+1)
    let f := realTape hn b j
    Safe s (program m P k s) ∧
      (∀ i, i < programN m P k → G.gate (s+i) = (program m P k s).gate i) ∧
      Inputs (dagTrace G (pins b f)) b.env G.size (programD m P k) (variables P (k+1))
        (precision P k) (graphPorts m P k) (invSystem P k j (assembled b) f) := by
  intro G s f
  have h := program_spec hn ha hj (inputs_rep s (program m P k) (pins b f))
  obtain ⟨_,hs,hg,ho⟩ := compile_spec (d := inputsDag s) (p := program m P k) (x := pins b f) h
  refine ⟨hs,hg,?_⟩
  rw [show G.size = s + programN m P k from graph_size .., ← program_out]
  exact ho

set_option exponentiation.threshold 640 in
theorem graph_budget : ∃ e c, ∀ m P k,
    let L := inputs m P (k+1)
    (graph m P k).size ≤ (L+2)^e ∧ programD m P k ≤ c * sizeBits L ^ 4 := by
  obtain ⟨a,c,h⟩ := inv_budget
  have poly (b : Nat) : Poly (fun l => (l+2)^b) := ⟨b,fun _ => Nat.le_refl _⟩
  obtain ⟨e,he⟩ := ((poly 612).add (poly 23)).add (poly a)
  refine ⟨e,1152+c,?_⟩
  intro m P k L
  obtain ⟨hn,hd⟩ := h m P k
  constructor
  · rw [graph_size, arity, programN, ← Nat.add_assoc, Nat.add_right_comm (inputs m P (k+1))]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (MixedInput.budget_poly m P (k+1))
      (suffix_le m P (k+1))) hn) (he L)
  · rw [programD, Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans (MixedInput.latency_le m P (k+1))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 4)))) hd

#print axioms pin_wires
#print axioms program_spec
#print axioms graph_size
#print axioms graph_spec
#print axioms graph_budget

end CCV.MixedInvRoute
