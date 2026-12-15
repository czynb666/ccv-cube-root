import CCV.Registers.Lower
import CCV.Generator.Address
import CCV.Generator.Frozen

namespace CCV.Registers

open CCV.Replay CCV.Generator

variable {d n w i S : Nat} {p : List Bool} {q : Option Bool} {s t : Bank d} {g : Gate}
  {a : Query d} {b : Stmt d} {j : Fin d}

/-- A register fragment can be used as a single-address instruction by C178. -/
def Stmt.address (b : Stmt d) (j out : Fin d) : Cmd :=
  .seq ((enter j).write false) (.seq b.lower ((leave out).write false))

theorem Runs.address (h : Runs (num p) w b (start j i) t) (out : Fin d)
    (hi : i < 2^w) (hp : num p < 2^w) (hs : d*w+1 ≤ S) :
    Exec p q S (b.address j out) ⟨p, word w i, []⟩ ⟨p, word w (t out), []⟩ :=
  .seq (enter_exec j i hs) (.seq (h.exec (Nat.zero_lt_of_lt j.isLt) (Fits.start j hi) hp hs)
    (leave_exec out t hs))

theorem Runs.sends (h : Runs n w b (start j i) t) (out : Fin d)
    (hi : i < 2^w) (hn : n < 2^w) (hs : d*w+1 ≤ S) :
    Address.Sends n w S (b.address j out) i (t out) := by
  intro q
  apply Runs.address (t := t) _ out hi _ hs
  · rwa [parameter_value]
  · rwa [parameter_value]

def Query.lower : Query d → Prog
  | .lit c => Address.literal c
  | .inp j => .pre ((leave j).write false) (.ret .inp)
  | .bin op l r => Address.binary op ((leave l).write false) ((leave r).write false)
  | .pre b a => .pre b.lower a.lower
  | .branch x y a b => Control.dispatch ((test x y).code false) a.lower b.lower

theorem Yields.done (h : Yields (num p) w a s g) (hd : 0 < d)
    (hf : Fits w s) (hp : num p < 2^w) (hs : d*w+1 ≤ S) :
    Done p q S a.lower (memory p w s) g.tag (g.out w q) := by
  have hb := Nat.le_of_succ_le hs
  have hw := Nat.le_trans (Nat.le_mul_of_pos_left w hd) hb
  induction h with
  | lit => exact .pre (Address.drain_exec _ (by rwa [memory_length])) (.ret (Nat.zero_le _))
  | inp => exact .pre (leave_exec _ _ hs) (.ret (by simpa [Gate.out]))
  | bin =>
    rcases q with _ | (_ | _)
    · exact .pre (.no rfl (Address.drain_exec _ (by rwa [memory_length]))) (.ret (Nat.zero_le _))
    · exact .pre (.yes rfl (.no rfl (leave_exec _ _ hs))) (.ret (by simpa [Gate.out]))
    · exact .pre (.yes rfl (.yes rfl (leave_exec _ _ hs))) (.ret (by simpa [Gate.out]))
  | pre h _ ih => exact .pre (h.exec hd hf hp hs) (ih (h.fits hp hf))
  | yes h _ ih => exact Control.dispatch_yes (compare_yes (c := false) hd hf hp hs h) (ih hf)
  | no h _ ih => exact Control.dispatch_no (compare_no (c := false) hd hf hp hs h) (ih hf)

def Query.program (a : Query d) (j : Fin d) : Prog := .pre ((enter j).write false) a.lower

def Query.gen (a : Query d) (j : Fin d) : Gen := (a.program j).compile

theorem Yields.run (h : Yields (num p) w a (start j i) g)
    (hi : i < 2^w) (hp : num p < 2^w) (hs : d*w+1 ≤ S) :
    let M := a.gen j
    Run M.step M.cost S (M.start p q (word w i)) (M.stop g.tag (g.out w q)) :=
  Done.compile (a := a.program j) (.pre (enter_exec j i hs)
    (h.done (Nat.zero_lt_of_lt j.isLt) (Fits.start j hi) hp hs))

theorem Yields.answers (h : Yields n w a (start j i) g)
    (hi : i < 2^w) (hn : n < 2^w) (hs : d*w+1 ≤ S) :
    Address.Answers n w S (a.program j) i g := by
  intro q
  refine .pre (enter_exec j i hs) ?_
  apply Yields.done _ (Nat.zero_lt_of_lt j.isLt) (Fits.start j hi) _ hs
  · rwa [parameter_value]
  · rwa [parameter_value]

theorem Query.realizes {D : Dag} (hw : D.size ≤ 2^w) (hp : num p < 2^w) (hs : d*w+1 ≤ S)
    (hr : ∀ i, i < D.size → Yields (num p) w a (start j i) (D.gate i)) :
    (a.gen j).Realizes p D w S := fun i hi _ => (hr i hi).run (Nat.lt_of_lt_of_le hi hw) hp hs

theorem Query.implements {D : Dag} (hw : D.size ≤ 2^w) (hx : D.inputs ≤ 2^w) (hp : num p < 2^w)
    (hr : ∀ i, i < D.size → Yields (num p) w a (start j i) (D.gate i)) :
    Implements (a.gen j) p D w (d*w+1) :=
  ⟨hw, hx, Query.realizes hw hp (Nat.le_refl _) hr⟩

theorem param_fits (n : Nat) {k : Nat} (hk : 0 < k) : n < 2^(k * sizeBits n) :=
  Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 2))
    (Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left (sizeBits n) hk)))

theorem log_budget (d k n : Nat) : d * (k * sizeBits n) + 1 ≤ (d*k+1) * sizeBits n := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.succ_pos _) _

variable {family : Nat → Dag} {k : Nat}

/-- A fixed source tree is compiled once. The hypotheses are only cardinality
    and correctness of natural-number register executions on valid gate IDs. -/
theorem Query.uniform (hk : 0 < k) (hg : ∀ n, (family n).size ≤ (n+2)^k)
    (hx : ∀ n, (family n).inputs ≤ (n+2)^k)
    (hr : ∀ n i, i < (family n).size → Yields n (k * sizeBits n) a (start j i) ((family n).gate i)) :
    LogUniform (a.gen j) family k (d*k+1) where
  gates := hg
  inputs := hx
  generate n := by
    apply Query.realizes (Nat.le_trans (hg n) (polynomial_fit n k)) _ (log_budget d k n)
    · rw [parameter_value]; exact hr n
    · rw [parameter_value]; exact param_fits n hk

theorem Query.frozen_uniform (h : LogUniform (a.gen j) family k (d*k+1)) :
    LogUniform (Frozen.freeze (a.gen j)).machine family k (d*k+1) := by
  rwa [Frozen.exact]

#print axioms Runs.sends
#print axioms Yields.run
#print axioms Query.implements
#print axioms Query.uniform
#print axioms Query.frozen_uniform

end CCV.Registers
