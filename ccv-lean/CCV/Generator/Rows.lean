import CCV.Generator.RowsDag
import CCV.Generator.Address
import CCV.Generator.Drive

namespace CCV.Generator.Rows

open CCV.Replay Address

def copyBit := binary .and .skip .skip

private def eof : Cmd :=
  .loop (fun v => v.param.isSome) (.act fun _ => ⟨.next, .keep, .keep⟩)

/-- Compare with zero by scanning to the end of the parameter. The
    comparison program rewinds the parameter before branching. -/
def onZero (yes no : Prog) : Prog :=
  .pre eof (Param.Rel.eq.dispatch (fun v => if v then yes else no))

def lower (k : Prog) : Nat → Prog
  | 0 => k
  | a+1 => onZero (literal false) (.pre Unary.dec (lower k a))

def raiseIndex : Nat → Prog
  | 0 => copyBit
  | a+1 => .pre Unary.inc (segment false (raiseIndex a) (literal false))

def row : Kind → Prog
  | .zero => literal false
  | .unit j => lower (onZero (literal true) (literal false)) j
  | .extend => segment false copyBit (literal false)
  | .push k => lower copyBit k
  | .drop k => raiseIndex k

def program (k : Kind) : Prog := segment false (.ret .inp) (row k)

variable {i w n S : Nat} {a b : Prog} {g : Gate} {k : Kind}

private theorem eof_exec {p r : List Bool} {q : Option Bool} (hs : w ≤ S) :
    Exec p q S eof ⟨r, word w i, []⟩ ⟨[], word w i, []⟩ := by
  induction r with
  | nil => exact .stop rfl (by simpa [Store.cost])
  | cons _ _ ih => exact .more rfl (.act ih.start_le ih.start_le) ih

theorem onZero_answers (hi : i < 2^w) (hs : w+1 ≤ S)
    (h : Answers n w S (if i = 0 then a else b) i g) :
    Answers n w S (onZero a b) i g := by
  intro q
  refine .pre (eof_exec (Nat.le_of_succ_le hs)) (Param.Rel.eq.dispatch_word _ hi hs ?_)
  by_cases hz : i = 0 <;> simpa [Param.Rel.eval, hz] using h q

private theorem copy_answers (hs : w ≤ S) : Answers n w S copyBit i (pass i) :=
  Answers.binary .and (Sends.skip hs) (Sends.skip hs)

theorem lower_answers {c : Prog} (f : Nat → Gate) (d : Nat) (hi : i < 2^w) (hs : w+1 ≤ S)
    (ok : ∀ j, j < 2^w → Answers n w S c j (f j)) :
    Answers n w S (lower c d) i (if d ≤ i then f (i-d) else .lit false) := by
  induction d generalizing i with
  | zero => simpa only [lower, Nat.zero_le, ite_true, Nat.sub_zero] using ok i hi
  | succ d ih =>
    apply onZero_answers hi hs
    cases i with
    | zero =>
      simp only [ite_true]
      exact Answers.literal (by omega) false
    | succ i =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
      exact Answers.pre (j := i) (fun _ => (Unary.exec_dec w i).mono (by omega)) (ih (by omega))

theorem raise_answers (d : Nat) (hi : i < n) (hn : n < 2^w) (hs : w+1 ≤ S) :
    Answers n w S (raiseIndex d) i (if d+i < n then pass (d+i) else .lit false) := by
  induction d generalizing i with
  | zero => rw [Nat.zero_add, ite_eq_left hi]; exact copy_answers (by omega)
  | succ d ih =>
    rw [show d+1+i = d+(i+1) by omega]
    refine Answers.pre (j := i+1) (fun _ => (Unary.exec_inc w i).mono (by omega)) ?_
    by_cases h : i+1 < n
    · exact Answers.low hs (by omega) h (ih h)
    have e : i+1 = n := by omega
    rw [e, ite_eq_right (by omega : ¬ d+n < n)]
    have top := Answers.high (a := raiseIndex d) (b := literal false) (extra := false)
      (i := 0) (n := n) hs (by simpa) (Answers.literal (by omega) false)
    exact top

theorem row_answers (hi : i < cols n k) (fit : i < 2^w) (hn : n < 2^w) (hs : w+1 ≤ S) :
    Answers n w S (row k) i (record n i k) := by
  have h : w ≤ S := by omega
  cases k with
  | zero => exact Answers.literal h false
  | unit j =>
    let f : Nat → Gate := fun u => .lit (decide (u = 0))
    have e : record n i (.unit j) = if j ≤ i then f (i-j) else .lit false := by
      rw [record]
      unfold f
      by_cases hj : j ≤ i
      · rw [ite_eq_left hj]
        by_cases he : i = j
        · simp [he]
        · rw [decide_eq_false he, decide_eq_false (by omega : ¬i-j = 0)]
      · rw [ite_eq_right hj, decide_eq_false (by omega : ¬i = j)]
    rw [e]
    apply lower_answers f _ fit hs
    intro u hu
    apply onZero_answers hu hs
    by_cases hz : u = 0
    · rw [ite_eq_left hz]; subst u; exact Answers.literal h true
    · simp only [f, hz, ite_false, decide_false]
      exact Answers.literal h false
  | extend =>
    by_cases low : i < n
    · rw [record, ite_eq_left low]
      exact Answers.low hs fit low (copy_answers h)
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
    rw [record, ite_eq_right low]
    exact Answers.high (extra := false) (i := u) hs fit (Answers.literal h false)
  | push j => exact lower_answers pass j fit hs (fun _ _ => copy_answers h)
  | drop j => exact raise_answers j hi hn hs

theorem answers (hi : i < (family k n).size) (hw : (family k n).size ≤ 2^w) (hs : w+1 ≤ S) :
    Answers n w S (program k) i ((family k n).gate i) := by
  have fit := Nat.lt_of_lt_of_le hi hw
  rw [size] at hi hw
  by_cases low : i < n
  · rw [input low]
    exact Answers.low hs fit low (Answers.input (by omega))
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
  have hu : u < cols n k := by omega
  rw [gate hu]
  exact Answers.high (extra := false) (i := u) hs fit (row_answers hu (by omega) (by omega) hs)

theorem realizes (hw : (family k n).size ≤ 2^w) (hs : w+1 ≤ S) :
    (program k).compile.Realizes (parameter n) (family k n) w S :=
  Answers.realizes (fun _ hi => answers hi hw hs)

theorem uniform (k : Kind) : LogUniform (program k).compile (family k) 2 3 where
  gates := size_bound k
  inputs n := Nat.le_trans (show n ≤ (family k n).size by rw [size]; omega) (size_bound k n)
  generate n := realizes (Nat.le_trans (size_bound k n) (polynomial_fit n 2))
    (by unfold sizeBits; omega)

def rootGen := (Prog.pre Param.add (.ret .inp)).compile

theorem root_run (n w i : Nat) :
    Run rootGen.step rootGen.cost w (rootGen.start (parameter n) none (word w i))
      (rootGen.stop .inp (word w (n+i))) := by
  rw [Nat.add_comm n i]
  exact Done.compile (a := .pre Param.add (.ret .inp))
    (.pre (Sends.add (n := n) (i := i) (Nat.le_refl w) false none) (.ret (by simp)))

theorem evaluate (x : List Bool) (hi : i < cols n k) :
    let s := Boot.start rootGen (program k).compile (parameter n) (word (2*sizeBits n) i)
    let b := 4 + 5 * sizeBits n
    ∃ t, Run.iter (Boot.next (parameter n) x) s t =
        some (.eval (final (program k).compile (word (2 * sizeBits n) (n+i))
          ((expr n k i).eval (CCV.Sharing.inputEnv x)))) ∧
      Run.peak (Boot.next (parameter n) x) Boot.live s t ≤ b ∧
      Boot.workspace (parameter n) x s t ≤ 9*b+16 := by
  obtain ⟨lt, hd, he⟩ := output x hi
  rw [← he]
  exact Boot.evaluate (root_run _ _ _) ((uniform k).implements n) x lt (by omega) (by omega)

#print axioms lower_answers
#print axioms raise_answers
#print axioms uniform
#print axioms evaluate

end CCV.Generator.Rows
