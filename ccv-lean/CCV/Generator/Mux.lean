import CCV.Generator.Address
import CCV.Generator.MuxDag

namespace CCV.Generator.Mux

open CCV.Replay Address

/-- Convert a patch-relative number back to an absolute gate number. -/
def absolute : Cmd := .seq Param.add (Param.addC true)

def Slot.code : Slot → Prog
  | .pad => literal false
  | .ctrl => binary .and Param.load Param.load
  | .lhs => binary .and (Division.divide 15) (Division.divide 15)
  | .rhs =>
    let src := Cmd.seq (Division.divide 15) (Param.addC true)
    binary .and src src
  | .pair op gap => .pre absolute (binary op (Unary.subConst gap) (Unary.subConst 1))

/-- There is no size parameter in this program. The first segment includes
    the control input, the second consists of the right-hand data bits. -/
def program : Prog :=
  segment true (.ret .inp) (segment false (.pre (Param.addC true) (.ret .inp))
    (Division.route 15 true (fun t => (recipe t).code)))

variable {n w S i : Nat}

private theorem absolute_exec (hs : w ≤ S) : Sends n w S absolute i (inputs n + i) := by
  rw [show inputs n + i = i + n + n + true.toNat by simp [inputs]; omega]
  exact (Sends.add hs false).seq (Sends.add hs true)

private theorem back (hs : w ≤ S) {k : Nat} (hk : k ≤ i) :
    Sends n w S (Unary.subConst k) i (i-k) := by
  have h := Sends.back (n := n) (i := i-k) hs k
  rwa [Nat.sub_add_cancel hk] at h

def Slot.check (t : Nat) : Slot → Bool
  | .pair _ gap => decide (gap ≤ t)
  | _ => true

private theorem leaf (hi : i < 2^w) (hs : w + 15 ≤ S) :
    Answers n w S (recipe (i%15)).code i (Slot.gate n (i/15) (inputs n+i) (recipe (i%15))) := by
  have h : w ≤ S := by omega
  have ok : ∀ t : Fin 15, (recipe t.val).check t.val = true := by decide
  have sane : (recipe (i%15)).check (i%15) = true := ok ⟨_, by omega⟩
  have div : Sends n w S (Division.divide 15) i (i/15) := Sends.divide (by decide) hi hs
  cases e : recipe (i%15) with
  | pad => exact Answers.literal h false
  | ctrl => exact Answers.binary .and (Sends.load h) (Sends.load h)
  | lhs => exact Answers.binary .and div div
  | rhs =>
    have src : Sends n w S (.seq (Division.divide 15) (Param.addC true)) i (right n (i/15)) := by
      rw [show right n (i/15) = i/15 + n + true.toNat by simp [right]; omega]
      exact div.seq (Sends.add h true)
    exact Answers.binary .and src src
  | pair op gap =>
    rw [e, Slot.check, decide_eq_true_eq] at sane
    exact Answers.pre (absolute_exec h) (Answers.binary op (back h (by omega))
      (back h (by unfold inputs; omega)))

theorem answers (hi : i < (family n).size) (hw : (family n).size ≤ 2^w) (hs : w+15 ≤ S) :
    Answers n w S program i ((family n).gate i) := by
  have fit := Nat.lt_of_lt_of_le hi hw
  rw [size] at hi
  have h : w+1 ≤ S := by omega
  have hw' : w ≤ S := by omega
  by_cases left : i < n+1
  · rw [gate_input (by unfold inputs; omega)]
    exact Answers.low h fit left (Answers.input hw')
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt left)
  refine Answers.high h fit ?_
  by_cases right : j < n
  · rw [gate_input (by unfold inputs; omega)]
    refine Answers.low h (by omega) right (Answers.pre (Sends.add hw' true) ?_)
    rw [show j + n + true.toNat = n + 1 + j by simp; omega]
    exact Answers.input hw'
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt right)
  refine Answers.high h (by rw [Bool.toNat_false]; omega) ?_
  rw [← Nat.add_assoc, ← show inputs n = n + 1 + n from rfl,
    gate_patch (by unfold inputs at hi; omega)]
  exact Answers.route (by decide) true (by omega) hs (leaf (by omega) hs)

theorem realizes (hw : (family n).size ≤ 2^w) (hs : w+15 ≤ S) :
    program.compile.Realizes (parameter n) (family n) w S :=
  Answers.realizes (fun _ hi => answers hi hw hs)

theorem uniform : LogUniform program.compile family 3 11 where
  gates := size_bound
  inputs n := Nat.le_trans (show inputs n ≤ (family n).size by rw [size]; omega) (size_bound n)
  generate n := by
    have h : 2 ≤ sizeBits n := by
      have := Nat.lt_log2_self (n := n+2)
      apply Nat.le_of_not_lt
      intro h
      have hz : (n+2).log2 = 0 := by unfold sizeBits at h; omega
      rw [hz] at this
      omega
    exact realizes (Nat.le_trans (size_bound n) (polynomial_fit n 3)) (by omega)

theorem pack_runs (n : Nat) :
    CCV.Sharing.InputRuns program.compile (parameter n) (3 * sizeBits n) (11 * sizeBits n)
        (inputs n) ∧
    CCV.Sharing.PackRuns program.compile (parameter n) (3 * sizeBits n) (11 * sizeBits n)
        (inputs n) (build n (inputs n)) :=
  (CCV.Sharing.fromInputs_realizes_iff (spec n []).1).mp (uniform.generate n)

theorem evaluate (x : List Bool) {j : Nat} (hj : j < n) :
    let root := word (3 * sizeBits n) (inputs n + j*15 + 14)
    let s := initial program.compile root
    let v := if x[n]?.getD false then x[j]?.getD false else x[right n j]?.getD false
    let b := 16 + 14 * sizeBits n
    ∃ t, Run.iter (step (parameter n) x) s t = some (final program.compile root v) ∧
      Run.peak (step (parameter n) x) cost s t ≤ b ∧ workBits (parameter n) x s t ≤ 9*b+16 := by
  obtain ⟨lt, hd, he⟩ := output x hj
  have h := uniform.evaluate n x lt hd
  rw [he] at h
  exact h

#print axioms answers
#print axioms uniform
#print axioms pack_runs
#print axioms evaluate

end CCV.Generator.Mux
