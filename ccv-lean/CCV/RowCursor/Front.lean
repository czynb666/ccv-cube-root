import CCV.RowCursor.Code
import CCV.RowCursor.Seed
import CCV.RowCursor.Finish
import CCV.RowCursor.RowBit
import CCV.RowCursor.Accept
import CCV.TreeCursor.Graph

namespace CCV.RowCursor.Front
open Registers Replay Sharing IndexExpr MuxCursor
open CCV.IndexExpr.Shape (dim)
open CCV.TreeCursor.Shape (eval_closed)

variable (s : TreeCursor.Shape) (cap : Expr 0)

def family (z : Nat) := s.original z (dim cap z)

/-- This branch is called only outside the input, squaring and port bands.
    Its `t-1` is the logical layer of the previous-row references. -/
def remaining {v : Nat} (w n m lim t p q : Expr v) : Term v :=
  .iteLt t 1 (seed w n m p q) <|
    .iteLt t (Rows.height w n m + 2) (finish w n m (t-1) p q) <|
      .iteLt p (11*n) (rowBit w n m (t-1) p q) (accept w n m lim)

def template := remaining s.w.wk s.n.wk s.m.wk cap.wk s.layer s.row s.col
def cut := TreeCursor.Twig.offset s.w.wk s.n.wk s.m.wk s.layer

def repair := (template s cap).code s.prefixLen s.cells (cut s) s.cells s.base s.pos s.power

def program := Code.select s.owns (Code.ofPatch s.route s.power) (repair s cap)

theorem eval_dim (z i : Nat) : cap.wk.eval z (arg i) = dim cap z := by
  rw [Expr.eval_wk]
  exact congrArg (fun x => cap.eval z x) (funext fun j => Fin.elim0 j)

private theorem remainder_eq (w n m lim t p q : Nat) (ht : t < Encoding.height w n m + 3)
    (hn : ¬ ((0 < t ∧ t ≤ Encoding.height w n m) ∨
      (t = Encoding.height w n m + 2 ∧ 11*n ≤ p ∧ p < 11*n + 2*n))) :
    (if t < 1 then RowLayout.seed w n m p q else
      if t < Encoding.height w n m + 2 then
        RowLayout.finish RowLayout.start w n m (RowLayout.prev w n m (t-1)) p q else
      if p < 11*n then RowLayout.rowBit RowLayout.start w n m (RowLayout.prev w n m (t-1)) p
        (RowLayout.rowQuery (11*n) q) else Encoding.accept w n m lim) =
      RowLayout.schedule w n m lim t p q := by
  cases t with
  | zero => rfl
  | succ t =>
    have hg : ¬t < Encoding.height w n m := by omega
    rw [ite_eq_right (show ¬t+1 < 1 by omega), RowLayout.schedule, ite_eq_right hg, Nat.add_sub_cancel]
    by_cases eq : t = Encoding.height w n m
    · rw [ite_eq_left eq, ite_eq_left (show t+1 < Encoding.height w n m + 2 by omega)]
    rw [ite_eq_right eq, ite_eq_right (show ¬ t+1 < Encoding.height w n m + 2 by omega), RowLayout.display]
    split
    · rfl
    · rw [ite_eq_right (show ¬p < 11*n + 2*n by omega)]

theorem eval_remaining {v : Nat} (w n m lim t p q : Expr v) (z : Nat) (x : Bank v)
    (ht : t.eval z x < Encoding.height (w.eval z x) (n.eval z x) (m.eval z x) + 3)
    (hn : ¬ ((0 < t.eval z x ∧ t.eval z x ≤ Encoding.height (w.eval z x) (n.eval z x) (m.eval z x)) ∨
      (t.eval z x = Encoding.height (w.eval z x) (n.eval z x) (m.eval z x) + 2 ∧
        11*n.eval z x ≤ p.eval z x ∧ p.eval z x < 11*n.eval z x + 2*n.eval z x))) :
    (remaining w n m lim t p q).eval z x = RowLayout.schedule (w.eval z x) (n.eval z x)
      (m.eval z x) (lim.eval z x) (t.eval z x) (p.eval z x) (q.eval z x) := by
  rw [remaining, Term.eval, eval_seed, Term.eval, eval_finish, Term.eval, eval_rowBit, eval_accept]
  exact remainder_eq _ _ _ _ _ _ _ ht hn

variable {s} {z i t u j : Nat}

theorem eval_template (a : s.At z i t u j) (ht : t < s.H z + 3)
    (hn : ¬ s.Band z t (u / RowLayout.pitch (s.N z))) :
    (template s cap).eval z (arg i) = s.schedule z (dim cap z) t
      (u / RowLayout.pitch (s.N z)) (u % RowLayout.pitch (s.N z)) := by
  have h := eval_remaining s.w.wk s.n.wk s.m.wk cap.wk s.layer s.row s.col z (arg i)
  rw [eval_dim cap, eval_closed, eval_closed, eval_closed, a.fields.1, a.coords.1, a.coords.2] at h
  exact h ht hn

theorem repair_spec (a : s.At z i t u j) (ht : t < s.H z + 3)
    (hn : ¬ s.Band z t (u / RowLayout.pitch (s.N z))) :
    (repair s cap).Spec z i ((family s cap z).gate i) := by
  have eq : (cut s).eval z (arg i) = (s.table z).count t := by
    rw [cut, TreeCursor.Twig.eval_offset, eval_closed, eval_closed, eval_closed, a.fields.1]
    rfl
  have spec := (template s cap).spec s.prefixLen s.cells (cut s) s.cells s.base s.pos s.power
    (s.table z) (Nat.lt_trans (a.lt ht) (s.size z)) (s.eval_prefix z i) (s.eval_cells z i)
    (s.eval_cells z i)
  rw [eq, eval_template cap a ht hn, a.fields.2.2.2, a.fields.2.2.1] at spec
  change (repair s cap).Spec z i ((s.runSheet z (s.schedule z (dim cap z))).gate i)
  rw [a.gate (s.original_valid z (dim cap z)) ht]
  exact spec

theorem spec (hi : i < (family s cap z).size) :
    (program s cap).Spec z i ((family s cap z).gate i) := by
  apply Code.select_spec
  split
  · rename_i on
    have h := (s.owns_iff z i).mp on
    exact Code.patch_spec (h.matches (dim cap z)) (Nat.lt_trans h.lt (s.size z))
  · rename_i off
    have h := fun e => off ((s.owns_iff z i).mpr e)
    have lo : (s.table z).inputs ≤ i := Nat.le_of_not_lt fun hp => h (.inl hp)
    obtain ⟨t, u, j, a, ht⟩ := TreeCursor.Shape.unpack lo hi
    exact repair_spec cap a ht (fun b => h (.inr ⟨t, u, j, a, b⟩))

theorem radius_le (s : TreeCursor.Shape) : s.power ≤ (program s cap).radius :=
  Nat.le_trans (Term.radius_le ..) (Code.select_right ..)

theorem uniform (s : TreeCursor.Shape) (cap : Expr 0) :
    let a := program s cap
    LogUniform a.gen (family s cap) a.exponent a.budget :=
  (program s cap).uniform s.power (radius_le cap s) (fun z => Nat.le_of_lt (s.size z))
    s.inputs (fun _ _ hi => spec cap hi)

#print axioms eval_template
#print axioms repair_spec
#print axioms spec
#print axioms uniform

end CCV.RowCursor.Front
