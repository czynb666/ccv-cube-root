import CCV.Registers.Rules
import CCV.Registers.Codec
import CCV.Registers.Control
import CCV.Registers.Scan
import CCV.Registers.Arithmetic

namespace CCV.Registers

open CCV.Replay CCV.Generator

variable {d e w S : Nat} {p : List Bool} {q : Option Bool} {s t : Bank d}

def Sweep.write (r : Sweep d e) (c : Bool) : Cmd := .seq (r.code c) Control.pop

theorem Sweep.write_exec (r : Sweep d e) (c : Bool) (s : Bank d) (hd : 0 < d)
    (hs : max d e * w + 1 ≤ S) :
    Exec p q S (r.write c) (memory p w s) ⟨p, pack (r.rows c (cols w s) p), []⟩ := by
  have h := r.code_exec (p := p) (q := q) (S := S) c (cols w s) hd (by rwa [cols_length])
  exact .seq h (Control.pop_exec h.end_le)

theorem enter_exec (j : Fin d) (i : Nat) (hs : d*w + 1 ≤ S) :
    Exec p q S ((enter j).write false) ⟨p, word w i, []⟩ (memory p w (start j i)) := by
  have hd := Nat.zero_lt_of_lt j.isLt
  have h := (enter j).write_exec (p := p) (q := q) (w := w) (S := S) false (fun _ => i)
    Nat.zero_lt_one (by rwa [Nat.max_eq_right hd])
  rw [enter_rows, memory, single_word] at h
  exact h

theorem leave_exec (j : Fin d) (s : Bank d) (hs : d*w + 1 ≤ S) :
    Exec p q S ((leave j).write false) (memory p w s) ⟨p, word w (s j), []⟩ := by
  have hd := Nat.zero_lt_of_lt j.isLt
  have h := (leave j).write_exec (p := p) (q := q) (w := w) (S := S) false s hd
    (by rwa [Nat.max_eq_left hd])
  rw [leave_rows, single_word] at h
  exact h

theorem compare_exec (x y : Arg d) (c : Bool) (hd : 0 < d) (hf : Fits w s)
    (hp : num p < 2^w) (hs : d*w + 1 ≤ S) :
    Exec p q S ((test x y).code c) (memory p w s)
      ⟨p, pack (cols w s), [decide (x.val (num p) s < y.val (num p) s + c.toNat)]⟩ := by
  have h := (test x y).code_exec (q := q) (p := p) (S := S) c (cols w s) hd
    (by rwa [cols_length, Nat.max_self])
  rw [test_rows, test_flag x y c hf hp] at h
  exact h

theorem compare_yes {x y : Arg d} {c : Bool} (hd : 0 < d) (hf : Fits w s)
    (hp : num p < 2^w) (hs : d*w + 1 ≤ S) (lt : x.val (num p) s < y.val (num p) s + c.toNat) :
    Exec p q S ((test x y).code c) (memory p w s) ⟨p, pack (cols w s), [true]⟩ := by
  simpa only [decide_eq_true lt] using compare_exec (q := q) x y c hd hf hp hs

theorem compare_no {x y : Arg d} {c : Bool} (hd : 0 < d) (hf : Fits w s)
    (hp : num p < 2^w) (hs : d*w + 1 ≤ S) (le : y.val (num p) s + c.toNat ≤ x.val (num p) s) :
    Exec p q S ((test x y).code c) (memory p w s) ⟨p, pack (cols w s), [false]⟩ := by
  simpa only [decide_eq_false (Nat.not_lt.mpr le)] using compare_exec (q := q) x y c hd hf hp hs

def Stmt.lower : Stmt d → Cmd
  | .skip => .skip
  | .add j x y c => (alu Param.adder j x y).write c
  | .sub j x y c => Control.choose ((test x y).code c)
      ((alu Param.adder j .zero .zero).write false) ((alu (Param.subtractor false) j x y).write c)
  | .seq a b => .seq a.lower b.lower
  | .branch x y a b => Control.choose ((test x y).code false) a.lower b.lower
  | .loop x y a => Control.repeatWhile ((test x y).code false) a.lower

private theorem add_exec (j : Fin d) (x y : Arg d) (c : Bool) (hd : 0 < d) (hf : Fits w s)
    (hp : num p < 2^w) (hs : d*w + 1 ≤ S) :
    Exec p q S ((alu Param.adder j x y).write c) (memory p w s)
      (memory p w (put s j (x.val (num p) s + y.val (num p) s + c.toNat))) := by
  have h := (alu Param.adder j x y).write_exec (p := p) (q := q) (w := w) (S := S) c s hd
    (by rwa [Nat.max_self])
  rw [alu_add j x y c hf hp] at h
  exact h

/-- Underflow is handled by an actual clear, even when a source aliases `j`. -/
private theorem sub_exec (j : Fin d) (x y : Arg d) (c : Bool) (hd : 0 < d) (hf : Fits w s)
    (hp : num p < 2^w) (hs : d*w + 1 ≤ S) :
    Exec p q S (Stmt.sub j x y c).lower (memory p w s)
      (memory p w (put s j (x.val (num p) s - (y.val (num p) s + c.toNat)))) := by
  rw [Stmt.lower]
  by_cases hl : x.val (num p) s < y.val (num p) s + c.toNat
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hl)]
    exact Control.choose_yes (compare_yes hd hf hp hs hl) (add_exec j .zero .zero false hd hf hp hs)
  · have le := Nat.le_of_not_lt hl
    have h := (alu (Param.subtractor false) j x y).write_exec (p := p) (q := q) (w := w)
      (S := S) c s hd (by rwa [Nat.max_self])
    rw [alu_sub j x y c hf hp le] at h
    exact Control.choose_no (compare_no hd hf hp hs le) h

/-- The same command works for all widths, all parameter encodings that fit,
    and all queries. There is no machine budget premise on individual steps. -/
theorem Runs.exec {a : Stmt d} (h : Runs (num p) w a s t) (hd : 0 < d)
    (hf : Fits w s) (hp : num p < 2^w) (hs : d*w + 1 ≤ S) :
    Exec p q S a.lower (memory p w s) (memory p w t) := by
  induction h with
  | skip => exact .skip (by rw [memory_cost]; omega)
  | add => exact add_exec _ _ _ _ hd hf hp hs
  | sub => exact sub_exec _ _ _ _ hd hf hp hs
  | seq h _ ih ik => exact .seq (ih hf) (ik (h.fits hp hf))
  | yes h _ ih => exact Control.choose_yes (compare_yes (c := false) hd hf hp hs h) (ih hf)
  | no h _ ih => exact Control.choose_no (compare_no (c := false) hd hf hp hs h) (ih hf)
  | stop h => exact Control.stop (compare_no (c := false) hd hf hp hs h)
  | more h ha _ ih ik =>
    exact Control.more (compare_yes (c := false) hd hf hp hs h) (ih hf) (ik (ha.fits hp hf))

#print axioms enter_exec
#print axioms leave_exec
#print axioms compare_exec
#print axioms Runs.exec

end CCV.Registers
