import CCV.MixedDigits.Decode

namespace CCV.MixedDigits.Labels
open IndexExpr
open Control (eqE eval_eqE)
open Dictionary (recover pop decodeOp)
open MixedStatic (Field)
open Path (describe col parent other)
variable {k v z : Nat} {s : Registers.Bank v}

def fetchBlock (tag pos a b x y start : Expr v) :=
  table tag (fun h => fetch pos (blocks (.ofExpr a) (.ofExpr b) (.ofExpr x) (.ofExpr y)
    (.ofExpr start) h)) 16

theorem eval_fetchBlock (tag pos a b x y start : Expr v) :
    mean z s (fetchBlock tag pos a b x y start) =
    ((layout (tag.eval z s) (a.eval z s) (b.eval z s) (x.eval z s) (y.eval z s)
      (start.eval z s))[pos.eval z s]?).getD ⟨0,0,0,0,0⟩ := by
  rw [fetchBlock, table_eval]
  split
  · rw [fetch_eval, blocks_eval]; rfl
  next h => rw [layout_large (Nat.le_of_not_lt h), List.getElem?_nil]; rfl

def normE (n t a b c : Expr v) : Expr v :=
  eqE t 1 (eqE c 1 3 2) (eqE t 10 (.iteLt a n t 0)
    (eqE t 14 (.iteLt a n (.iteLt b n t 0) 0) (eqE t 15 (.iteLt a n t 0) t)))

theorem eval_normE (n t a b c : Expr v) :
    (normE n t a b c).eval z s = norm (n.eval z s) (t.eval z s) (a.eval z s) (b.eval z s)
      (decide (c.eval z s = 1)) := by
  simp only [normE, eval_eqE, Expr.eval, norm, decide_eq_true_eq]
  by_cases h : a.eval z s < n.eval z s <;> simp [h] <;> rfl

def clipE (n a : Expr v) : Expr v := .iteLt a n a 0

def raw (n X Y : Expr v) (g : Nat → Expr v) :=
  let tag := g 1
  let a := g 10 - 1
  let b := eqE (g 2) (g 3) a (g 11 - 1)
  let x := eqE tag 12 (clipE n (g 6)) (g 4)
  let y := eqE tag 12 (clipE n (eqE Y X (g 6) (g 7))) (g 5)
  fetchBlock (normE n tag (g 4) (g 5) (g 8)) (g 0) a b x y (g 9)

private theorem op_eq (x : Nat) : x-1 = (decodeOp x).getD 0 := by cases x <;> rfl

theorem eval_raw {n X Y : Expr v} {x y : Fin (k+1)} (hn : n.eval z s = k+1)
    (hx : X.eval z s = x.val) (hy : Y.eval z s = y.val) {g : Nat → Expr v} {R u : Nat}
    (hg : ∀ i, (g i).eval z s = pop R u i) :
    mean z s (raw n X Y g) = info x y (recover x y R u) := by
  let w := pop R u
  let rs := localRows x y {tag := w 1, p := w 2, q := w 3, a := w 4, b := w 5}
    (w 6) (w 7) (decide (w 8 = 1)) (w 9) (decodeOp (w 10)) (decodeOp (w 11))
  have hh : recover x y R u = rs[w 0]? := rfl
  rw [raw, eval_fetchBlock, eval_normE, hh, info, ← List.getElem?_map]
  unfold rs w
  rw [layout_eq]
  have hclip (e : Expr v) : (clipE n e).eval z s = clip (k+1) (e.eval z s) := by
    change (if e.eval z s < n.eval z s then e.eval z s else 0) = _
    rw [hn]; rfl
  have hsub (i : Nat) : (g i - 1).eval z s = (decodeOp (pop R u i)).getD 0 := by
    change (g i).eval z s - 1 = _
    rw [hg, op_eq]
  simp only [eval_eqE, hclip, hsub, hn, hx, hy, hg]
  rfl

def applyMode (m : Expr v) (x : Code v) :=
  mux (eqE (.iteLt x.tag.term 3 0 1) m 1 0) x ⟨0,x.p,x.q,0,0⟩

theorem eval_mode (m : Expr v) (x : Code v) :
    mean z s (applyMode m x) = filter (m.eval z s) (mean z s x) := by
  rw [applyMode, eval_mux, eval_eqE, Expr.eval, x.tag.spec]
  change (if (if (if x.tag.val z s < 3 then 0 else 1) = m.eval z s then (1 : Nat) else 0) = 0
      then _ else _) = _
  by_cases h : (if x.tag.val z s < 3 then 0 else 1) = m.eval z s
  · rw [ite_eq_left h, ite_eq_right (by decide : (1 : Nat) ≠ 0)]
    exact (ite_eq_left (show (if (mean z s x).tag < 3 then 0 else 1) = m.eval z s from h)).symm
  · rw [ite_eq_right h, ite_eq_left rfl]
    exact (ite_eq_right (show ¬(if (mean z s x).tag < 3 then 0 else 1) = m.eval z s from h)).symm

def decode (m P K r mode u : Expr v) :=
  let n := K+1
  let X := eqE mode 1 (r%n - 1) K
  applyMode mode (raw n X K (UnaryRow.popE (UnaryRow.radixE m P K) u))

def picked (m P k : Nat) (F : Field) (u : Nat) :=
  recover (F.probe k) (Fin.last k) (Dictionary.radix m P (k+1)) u

theorem decoded (m P K r md u : Expr v) (F : Field) (hr : r.eval z s = col F)
    (hm : md.eval z s = mode F) :
    let q := picked (m.eval z s) (P.eval z s) (K.eval z s) F (u.eval z s)
    mean z s (decode m P K r md u) =
      ⟨(describe F q).tag, parent q, other q, (describe F q).left, (describe F q).right⟩ := by
  intro q
  have hx : (eqE md 1 (r%(K+1)-1) K).eval z s = (F.probe (K.eval z s)).val := by
    rw [eval_eqE, hm]
    change (if mode F = 1 then r.eval z s % (K.eval z s+1) - 1 else K.eval z s) = _
    rw [hr]; cases F <;> rfl
  rw [decode, eval_mode, hm, ← info_eq F q]
  apply congrArg (filter (mode F))
  refine eval_raw rfl hx rfl ?_
  intro i
  rw [UnaryRow.eval_popE, UnaryRow.eval_radixE]

#print axioms eval_raw
#print axioms decoded
end CCV.MixedDigits.Labels
