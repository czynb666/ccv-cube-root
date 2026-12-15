import CCV.MixedDigits.Raw

namespace CCV.MixedDigits.Labels
open IndexExpr
open MixedStatic (Field)
open Path (col describe parent other walk opcode)
open MixedInput (inputs)
open MixedSchedule (variables pad)

variable {v z k : Nat} {s : Registers.Bank v}

def feed (K P p r d path : Expr v) (u : Code v) :=
  let w := Control.ShortCode.width P
  let n := K+1
  let t := p/(w*n)
  let c := p%(w*n)%n
  let cap := Form.ofExpr (r+1)
  Path.reader K w t c r (u.p.least cap).term (u.q.least cap).term u.x.term u.y.term u.tag.term
    n d path

theorem eval_feed {K r : Expr v} (P p d path : Expr v) (u : Code v) (F : Field) (q : Path.Candidate k)
    (hk : K.eval z s = k) (hr : r.eval z s = col F)
    (hu : mean z s u = ⟨(describe F q).tag, parent q, other q, (describe F q).left, (describe F q).right⟩) :
    (feed K P p r d path u).eval z s =
      opcode (walk (flat (P.eval z s) (p.eval z s) F q) (d.eval z s) (path.eval z s)) := by
  let w := Control.ShortCode.width P
  let t := p / (w*(K+1))
  let c := p % (w*(K+1)) % (K+1)
  let cap := Form.ofExpr (r+1)
  have hn : (K+1).eval z s = k+1 := congrArg Nat.succ hk
  have hw : w.eval z s = pad (P.eval z s) := Control.ShortCode.eval_width ..
  have ht : t.eval z s = p.eval z s / (pad (P.eval z s)*(k+1)) := by
    change p.eval z s / (w.eval z s * (K+1).eval z s) = _; rw [hw,hn]
  have hc : c.eval z s = p.eval z s % (pad (P.eval z s)*(k+1)) % (k+1) := by
    change p.eval z s % (w.eval z s * (K+1).eval z s) % (K+1).eval z s = _; rw [hw,hn]
  have hcap : cap.val z s = col F+1 := congrArg Nat.succ hr
  simp only [mean, Cell.map, Cell.mk.injEq] at hu
  obtain ⟨htag,ha,hb,hx,hy⟩ := hu
  have clip (e : Form v) : (e.least cap).term.eval z s = min (e.val z s) (col F+1) := by
    rw [(e.least cap).spec, ← hcap]; rfl
  have h := Path.reader_ok F q w t c hk hr ((clip u.p).trans (congrArg (min · (col F+1)) ha))
    ((clip u.q).trans (congrArg (min · (col F+1)) hb)) ((u.x.spec z s).trans hx)
    ((u.y.spec z s).trans hy) ((u.tag.spec z s).trans htag)
  rw [hw,ht,hc] at h
  exact h (K+1) d path hn

/-- m, P, k, flat row, column, field class, raw key, path length, packed path.
    Neither the local operator nor either of its operands is supplied. -/
def args (m P k p : Nat) (F : Field) (u d path : Nat) : Registers.Bank 9 :=
  push m (push P (push k (push p (push (col F) (push (mode F) (push u (push d
    (push path Control.empty))))))))

def program : Expr 9 :=
  feed (.var 2) (.var 1) (.var 3) (.var 4) (.var 7) (.var 8)
    (decode (.var 0) (.var 1) (.var 2) (.var 4) (.var 5) (.var 6))

theorem eval_program (z m P k p : Nat) (F : Field) (u d path : Nat) :
    program.eval z (args m P k p F u d path) = opcode (walk (job m P k p F u) d path) := by
  let s := args m P k p F u d path
  have h := decoded (z := z) (s := s) (.var 0) (.var 1) (.var 2) (.var 4) (.var 5) (.var 6) F rfl rfl
  exact eval_feed (z := z) (s := s) (K := .var 2) (r := .var 4) (.var 1) (.var 3)
    (.var 7) (.var 8) _ F (picked m P k F u) rfl rfl h

theorem args_short : ∃ e, ∀ m P k p F u d path, 0 < P → p < variables P (k+1) →
    Field.InRange (variables P (k+1)) F → u < Dictionary.count m P (k+1) → d ≤ levels →
    path < (k+1)^d → Control.Short e (inputs m P (k+1)) (args m P k p F u d path) := by
  let count : Expr 3 := (UnaryRow.radixE (.var 0) (.var 1) (.var 2)).powC 12
  let e := max 40 (count.degree 1)
  refine ⟨e, ?_⟩
  intro m P k p F u d path hP hp hf hu hd hpath
  let L := inputs m P (k+1)
  obtain ⟨h,_,hbound⟩ := MixedSchedule.Bounds.nonempty m (k+1) hP
  have hn : m + P + (k+1) ≤ L := h
  have he : 40 ≤ e := Nat.le_max_left ..
  have hv : variables P (k+1)+2 ≤ (L+2)^e :=
    Nat.le_trans hbound.vars.poly (Nat.pow_le_pow_right (by omega) (by omega))
  have hc : col F < (L+2)^e ∧ mode F < (L+2)^e := by
    cases F with
    | A r => change r < variables P (k+1) at hf; change r < _ ∧ 1 < _; omega
    | u => change 0 < _ ∧ 0 < _; omega
    | Q => change 0 < _ ∧ 2 < _; omega
  have hpath' : path < (L+2)^e := Nat.lt_of_lt_of_le hpath (Nat.le_trans
    (Nat.pow_le_pow_right (Nat.succ_pos k) (Nat.le_trans hd he)) (Nat.pow_le_pow_left (by omega) _))
  have hL : L+2 ≤ (L+2)^e := Nat.le_self_pow (by omega) _
  have hfix : 41 ≤ (L+2)^e := Nat.le_trans (by decide : 41 ≤ 2^40)
    (Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) he))
  let t := push m (push P (push k Control.empty))
  have hshort : Control.Short 1 L t := by
    unfold t
    repeat' first | exact Control.short_empty _ _ | apply Control.Short.push _ (by rw [Nat.pow_one]; omega)
  have hh : count.eval L t = Dictionary.count m P (k+1) := by
    unfold count
    rw [Expr.eval_powC, UnaryRow.eval_radixE]; rfl
  rw [← hh] at hu
  have hu' : u < (L+2)^e := Nat.lt_trans hu (count.small_of_bound 1 L t hshort
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_right ..))).lt
  unfold levels at hd
  change Control.Short e L _
  unfold args
  repeat' first | exact Control.short_empty _ _ | apply Control.Short.push _ (by omega)

/-- Uniform arithmetic-node labels for the full padded dictionary, not only
    those which can be reached by an accepted description. -/
theorem uniform : ∃ e, ∀ m P k p F u d path, 0 < P → p < variables P (k+1) →
    Field.InRange (variables P (k+1)) F → u < Dictionary.count m P (k+1) → d ≤ levels →
    path < (k+1)^d → Control.Computes e program (inputs m P (k+1)) (args m P k p F u d path)
      (opcode (walk (job m P k p F u) d path)) := by
  obtain ⟨e,he⟩ := args_short
  refine ⟨e, ?_⟩
  intro m P k p F u d path hP hp hf hu hd hpath
  rw [← eval_program (inputs m P (k+1))]
  exact Control.computes _ (he m P k p F u d path hP hp hf hu hd hpath)

#print axioms eval_program
#print axioms args_short
#print axioms uniform
end CCV.MixedDigits.Labels
