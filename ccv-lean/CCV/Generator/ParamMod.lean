import CCV.Generator.ParamFlags
import CCV.Generator.Unary

namespace CCV.Generator.Param
open CCV.Replay

variable {p : List Bool} {q : Option Bool} {w i : Nat}

private def toEnd : Cmd :=
  .loop (fun v => v.param.isSome) (.act fun _ => ⟨.next, .keep, .keep⟩)

private theorem toEnd_exec (d a : List Bool) (hs : a.length ≤ w) :
    Exec p q w toEnd ⟨d, a, []⟩ ⟨[], a, []⟩ := by
  induction d with
  | nil => exact .stop rfl hs
  | cons _ _ ih => exact .more rfl (.act hs hs) ih

/-- EOF is the break signal. A successful subtraction leaves the head at
    the start of the nonempty tape, so no extra loop marker is needed. -/
private def reduce : Cmd :=
  .loop (fun v => v.param.isSome)
    (.seq rewind (Rel.lt.branch (fun done => if done then toEnd else sub)))

/-- Repeated subtraction by a run-time divisor. Skip the loop entirely for
    zero, including the empty tape; `Nat.mod` then returns the dividend. -/
def remainder : Cmd := .seq firstOne (.seq reduce rewind)

private theorem reduce_exec (hp : 0 < num p) (hi : i < 2^w) (d : List Bool)
    (hd : d.head?.isSome = true) :
    Exec p q w reduce ⟨d, word w i, []⟩ ⟨[], word w (i % num p), []⟩ := by
  induction i using Nat.strongRecOn generalizing d with
  | ind i ih =>
    have start := rewind_exec (p := p) (q := q) (S := w) d (word w i) [] (by simp)
    by_cases h : i < num p
    · rw [Nat.mod_eq_of_lt h]
      refine .more hd (.seq start (Rel.lt.branch_word _ hi ?_)) (.stop rfl (by simp [Store.cost]))
      simp only [Rel.eval, h, decide_true, ite_true]
      exact toEnd_exec p _ (by simp)
    · have hn := Nat.le_of_not_gt h
      have head : p.head?.isSome = true := by
        cases p with
        | nil => simp at hp
        | cons => rfl
      have tail := ih (i - num p) (by omega) (by omega) p head
      have e : (i - num p) % num p = i % num p := by
        rw [← Nat.add_mod_right (i - num p) (num p), Nat.sub_add_cancel hn]
      rw [e] at tail
      refine .more hd (.seq start (Rel.lt.branch_word _ hi ?_)) tail
      simp only [Rel.eval, h, decide_false, Bool.false_eq_true, ite_false]
      exact exec_sub w i hn

theorem exec_remainder (hi : i < 2^w) :
    Exec p q w remainder ⟨p, word w i, []⟩ ⟨p, word w (i % num p), []⟩ := by
  obtain ⟨d, start, e⟩ := firstOne_exec (p := p) (q := q) (S := w) p (word w i) [] (by simp)
  refine .seq start ?_
  by_cases hp : 0 < num p
  · rw [decide_eq_true hp] at e
    exact .seq (reduce_exec hp hi d e) (rewind_exec _ _ _ (by simp))
  · rw [decide_eq_false hp] at e
    rw [show num p = 0 by omega, Nat.mod_zero]
    exact .seq (.stop e start.end_le) (rewind_exec _ _ _ start.end_le)

theorem remainder_states : (Unary.machine remainder).states = 166 := by rfl

/-- A single compiled finite table, all widths, all query bits, and even
    noncanonical binary parameters. This is a space claim, not a time bound. -/
theorem remainder_peak (p : List Bool) (q : Option Bool) (w i : Nat) :
    let g := Unary.machine remainder
    ∃ n, Run.iter g.step (g.start p q (word w i)) n =
        some (g.stop .inp (word w (i % 2^w % num p))) ∧
      Run.peak g.step g.cost (g.start p q (word w i)) n = w := by
  have h := exec_remainder (p := p) (q := q) (Nat.mod_lt i (Nat.two_pow_pos w))
  rw [Unary.word_mod w i] at h
  exact Unary.exact_peak h

#print axioms exec_remainder
#print axioms remainder_states
#print axioms remainder_peak

end CCV.Generator.Param
