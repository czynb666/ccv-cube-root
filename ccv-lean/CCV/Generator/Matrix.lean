import CCV.Generator.Scale
import CCV.Generator.ParamMod
import CCV.Generator.Address
import CCV.Generator.Drive

namespace CCV.Generator.Matrix

open CCV.Replay Address

/-- Two words in the input prefix, followed by their outer product in
    row-major order. `.and` is the partial-product matrix. -/
def record (op : Op) (n i : Nat) : Gate :=
  if i < n+n then .inp i else .bin op ((i-(n+n))/n) (n+(i-(n+n))%n)

def family (op : Op) (n : Nat) : Dag where
  inputs := n+n
  size := n+n+n*n
  gate := record op n
  wf := by
    intro i hi
    rw [record]
    split
    · assumption
    next hl =>
      have hn : 0 < n := by cases n <;> simp_all
      have := Nat.mod_lt (i-(n+n)) hn
      have := (Nat.div_lt_iff_lt_mul hn).mpr (by omega : i-(n+n) < n*n)
      exact And.intro (by omega) (by omega)

def cell (op : Op) := binary op (Register.quotient 2) (.seq Param.remainder Param.add)

def program (op : Op) := segment false (.ret .inp)
  (segment false (.pre Param.add (.ret .inp)) (cell op))

def rootGen := (Prog.pre (.seq (Register.times 2) (.seq Param.add Param.add)) (.ret .inp)).compile

variable {n i j w S : Nat} {op : Op}

theorem size_bound (op : Op) (n : Nat) : (family op n).size ≤ (n+2)^2 := by
  change n+n+n*n ≤ _
  rw [Nat.pow_succ, Nat.pow_one, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

theorem cell_answers (hw : w = 2*sizeBits n) (hs : 2*w+1 ≤ S)
    (hn : 0 < n) (hp : n < 2^w) (hi : i < 2^w) :
    Answers n w S (cell op) i (.bin op (i/n) (n+i%n)) := by
  apply Answers.binary
  · intro q
    have h := Register.quotient_exec (q := q) (p := parameter n) (k := 2)
      (by simpa only [parameter, length_word]) hi
      (by rw [parameter_value]; exact hp) (by rw [parameter_value]; exact hn)
    rw [parameter_value] at h
    exact h.mono hs
  · have h : Sends n w S Param.remainder i (i%n) := by
      intro q
      have r := Param.exec_remainder (p := parameter n) (q := q) hi
      rw [parameter_value] at r
      exact r.mono (by omega)
    rw [Nat.add_comm n]
    exact h.seq (Sends.add (by omega) false)

theorem answers (hw : w = 2*sizeBits n) (hs : 2*w+1 ≤ S) (hi : i < (family op n).size) :
    Answers n w S (program op) i ((family op n).gate i) := by
  have fit : i < 2^w := by
    rw [hw]
    exact Nat.lt_of_lt_of_le hi (Nat.le_trans (size_bound op n) (polynomial_fit n 2))
  change i < n+n+n*n at hi
  change Answers _ _ _ _ _ (record op n i)
  have H : w+1 ≤ S := by omega
  by_cases h : i < n
  · rw [record, ite_eq_left (by omega : i < n+n)]
    exact Answers.low H fit h (Answers.input (by omega))
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  refine Answers.high (extra := false) (i := a) H fit ?_
  by_cases h' : a < n
  · rw [record, ite_eq_left (by omega : n+a < n+n)]
    refine Answers.low H (by omega) h' (Answers.pre (Sends.add (by omega) false) ?_)
    rw [Nat.add_comm n]
    exact Answers.input (by omega)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h')
  refine Answers.high (extra := false) (i := b) H (by rw [Bool.toNat_false]; omega) ?_
  rw [record, ← Nat.add_assoc, ite_eq_right (by omega : ¬n+n+b < n+n), Nat.add_sub_cancel_left]
  exact cell_answers hw hs (by cases n <;> simp_all) (by omega) (by omega)

theorem uniform (op : Op) : LogUniform (program op).compile (family op) 2 5 where
  gates := size_bound op
  inputs n := Nat.le_trans (Nat.le_add_right _ _) (size_bound op n)
  generate n := Answers.realizes (fun _ hi => answers rfl (by unfold sizeBits; omega) hi)

theorem entry (x : List Bool) (hi : i < n) (hj : j < n) :
    let D := family op n
    let a := n+n+(i*n+j)
    a < D.size ∧ D.depth a = 1 ∧
      D.eval x a = op.eval (x[i]?.getD false) (x[n+j]?.getD false) := by
  intro D a
  have hn := Nat.zero_lt_of_lt hj
  have fit : a < D.size := Nat.add_lt_add_left ((Nat.div_lt_iff_lt_mul hn).mp
    (by rw [Nat.add_comm (i*n), Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, Nat.zero_add];
        exact hi)) _
  have g : D.gate a = .bin op i (n+j) := by
    change record op n (n+n+(i*n+j)) = _
    rw [record, ite_eq_right (by omega : ¬n+n+(i*n+j) < n+n), Nat.add_sub_cancel_left,
      Nat.add_comm (i*n), Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.zero_add]
  have leaf (v : Nat) (hv : v < n+n) : D.depth v = 0 ∧ D.eval x v = x[v]?.getD false := by
    have lt : v < D.size := Nat.lt_of_lt_of_le hv (Nat.le_add_right _ _)
    have e : D.gate v = .inp v := ite_eq_left hv
    exact ⟨D.depth_inp lt e, D.eval_inp x lt e⟩
  obtain ⟨dl,el⟩ := leaf i (by omega)
  obtain ⟨dr,er⟩ := leaf (n+j) (by omega)
  rw [D.depth_bin fit g, D.eval_bin x fit g, dl, dr, el, er]
  exact ⟨fit, rfl, rfl⟩

theorem row_start (hw : w = 2*sizeBits n) (hi : i < 2^w) :
    Run rootGen.step rootGen.cost (2*w+1) (rootGen.start (parameter n) none (word w i))
      (rootGen.stop .inp (word w (n+n+(i*n+0)))) := by
  have h := Register.times_exec (q := none) (p := parameter n) (k := 2)
    (by simpa only [parameter, length_word]) hi
  rw [parameter_value] at h
  have hs : w ≤ 2*w+1 := by omega
  rw [show n+n+(i*n+0) = i*n+n+n by omega]
  exact Done.compile (a := .pre (.seq (Register.times 2) (.seq Param.add Param.add)) (.ret .inp))
    (.pre (.seq h (.seq (Sends.add hs false none) (Sends.add hs false none))) (.ret (by simpa)))

theorem evaluate (op : Op) (x : List Bool) (hi : i < n) (hj : j < n) :
    let root := word (2*sizeBits n) (n+n+(i*n+j))
    let s := initial (program op).compile root
    let b := 4 + 7*sizeBits n
    ∃ t, Run.iter (step (parameter n) x) s t = some
        (final (program op).compile root (op.eval (x[i]?.getD false) (x[n+j]?.getD false))) ∧
      Run.peak (step (parameter n) x) cost s t ≤ b ∧ workBits (parameter n) x s t ≤ 9*b+16 := by
  obtain ⟨lt, hd, he⟩ := entry (op := op) x hi hj
  have h := (uniform op).evaluate n x lt (Nat.le_of_eq hd)
  rw [he] at h
  exact h

/-- The query is the row index. The multiplication generating its physical
    starting address is included in the measured resource bounds. -/
theorem partial_product (x : List Bool) (hi : i < n) :
    let w := 2*sizeBits n
    let s := Boot.start rootGen (program .and).compile (parameter n) (word w i)
    let b := 4 + 7*sizeBits n
    ∃ t, Run.iter (Boot.next (parameter n) x) s t =
        some (.eval (final (program .and).compile (word w (n+n+(i*n+0)))
          (x[i]?.getD false && x[n]?.getD false))) ∧
      Run.peak (Boot.next (parameter n) x) Boot.live s t ≤ b ∧ Boot.workspace (parameter n) x s t ≤ 9*b+16 := by
  intro w s b
  have hg := ((uniform .and).implements n)
  have hw : i < 2^w := Nat.lt_of_lt_of_le hi
    (Nat.le_trans (Nat.le_add_right _ _) hg.inputs)
  obtain ⟨lt,hd,he⟩ := entry (op := .and) x hi (Nat.zero_lt_of_lt hi)
  have h := Boot.evaluate (row_start (n := n) rfl hw) hg x lt (B := b)
    (by unfold b; omega) (by unfold b; omega)
  rw [he] at h
  exact h

#print axioms uniform
#print axioms entry
#print axioms row_start
#print axioms evaluate
#print axioms partial_product

end CCV.Generator.Matrix
