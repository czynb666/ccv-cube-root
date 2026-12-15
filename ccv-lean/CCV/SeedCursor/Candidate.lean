import CCV.SeedCursor.Coordinate
import CCV.SeedCursor.Keys
import CCV.SeedCursor.Post
import CCV.SeedCursor.RatBit
import CCV.SeedCursor.Header
import CCV.MixedSchedule.BootSelect

namespace CCV.SeedCursor
open IndexExpr Registers MixedSchedule RowCursor

variable {v a : Nat}

theorem raw_none (c : Fin (a+1)) : Boot.raw none c = 0 := by
  cases c using Fin.cases <;> rfl

def candidate (N C T I J R : Expr v) : Q v :=
  let K := rowKey N T I J R
  Q.iteLt K 1 Q.zero (coordinate N C K I J)

theorem eval_candidate (N C T I J R : Expr v) (z : Nat) (x : Bank v) (p q : Nat)
    (hn : 3 ≤ a+1) (c : Fin (a+1)) (hN : N.eval z x = a+1) (hc : C.eval z x = c.val) :
    (candidate N C T I J R).eval z x = Boot.raw
      (Congruence.Boot.chunk hn ((record (a+1) (T.eval z x) p q (I.eval z x)
        (J.eval z x)).parse.getD .pad))[R.eval z x]?.join c := by
  let h := record (a+1) (T.eval z x) p q (I.eval z x) (J.eval z x)
  have hk := eval_rowKey N T I J R z x p q (by omega)
  rw [hN] at hk
  rw [candidate, Q.eval_iteLt, chunk_rows, List.getElem?_map]
  change (if (rowKey N T I J R).eval z x < 1 then _ else _) =
    Boot.raw ((selected h (R.eval z x)).map (fun u => some (Spin.Coordinates.encode u.mat))).join c
  cases hs : selected h (R.eval z x) with
  | none =>
    have he : (rowKey N T I J R).eval z x = 0 := hk.trans (by rw [show selected h _ = _ from hs]; rfl)
    rw [he, ite_eq_left Nat.zero_lt_one, Q.eval_zero]
    exact (raw_none c).symm
  | some u =>
    have he : (rowKey N T I J R).eval z x = u.key := hk.trans (by rw [show selected h _ = _ from hs]; rfl)
    rw [ite_eq_right (Nat.not_lt.mpr (show 1 ≤ (rowKey N T I J R).eval z x by rw [he]; exact u.key_pos))]
    exact eval_coordinate N C _ I J z x hn u c hN hc he (selected_labels hs)

def digit (d : Bool) (s j : Nat) (a : Rat) : Bool :=
  if d then Encoding.Extra.digit a.den j else (BitVec.ofInt s a.num).getLsbD j

def test (d : Bool) (s j : Nat) (c : Fin (a+1)) : Boot.Test a :=
  fun w => digit d s j (Boot.raw w c)

theorem eval_digit (d : Bool) (s j : Expr v) (e : Q v) (z : Nat) (x : Bank v) :
    (Q.bit d s j e).eval z x = (digit d (s.eval z x) (j.eval z x) (e.eval z x)).toNat := by
  rw [Q.eval_bit_total]
  cases d <;> rfl

/-- The two arithmetic choices here must yield one literal, not an additional XOR gate. -/
def relative (d : Bool) (s j : Expr v) (e : Q v) : Term v :=
  let b := Q.bit d s j e
  .iteLt (Q.bit d s j Q.zero) 1 (.iteLt b 1 (.lit false) (.lit true))
    (.iteLt b 1 (.lit true) (.lit false))

theorem eval_relative (d : Bool) (s j : Expr v) (e : Q v) (z : Nat) (x : Bank v) :
    (relative d s j e).eval z x = .lit (digit d (s.eval z x) (j.eval z x) 0 ^^
      digit d (s.eval z x) (j.eval z x) (e.eval z x)) := by
  simp only [relative, Term.eval, eval_digit, Q.eval_zero]
  cases digit d (s.eval z x) (j.eval z x) 0 <;>
    cases digit d (s.eval z x) (j.eval z x) (e.eval z x) <;> rfl

private theorem header_congr {m P N r : Nat} {f g : Encoding.Extra.Mixed.Record N → Words.Expr}
    (h : ∀ t p q i j, f (record N t p q i j) = g (record N t p q i j)) :
    Encoding.Extra.Mixed.header m P N r f = Encoding.Extra.Mixed.header m P N r g := by
  unfold Encoding.Extra.Mixed.header
  dsimp only
  iterate 5 apply congrArg; funext
  exact h _ _ _ _ _

def localBit (d : Bool) (m P N r R C s j : Expr v) : Term v :=
  header m P N r <| relative d s.wk.wk.wk.wk.wk j.wk.wk.wk.wk.wk
    (candidate N.wk.wk.wk.wk.wk C.wk.wk.wk.wk.wk (.var 4) (.var 1) (.var 0) R.wk.wk.wk.wk.wk)

theorem eval_localBit (d : Bool) (m P N r R C s j : Expr v) (z : Nat) (x : Bank v)
    (hn : 3 ≤ a+1) (c : Fin (a+1)) (u : Fin (P.eval z x)) (l : Fin 17)
    (hN : N.eval z x = a+1) (hc : C.eval z x = c.val)
    (hu : r.eval z x = u.val) (hl : R.eval z x = l.val) :
    (localBit d m P N r R C s j).eval z x =
      Boot.localExpr hn (m.eval z x) u l (fun w => test d (s.eval z x) (j.eval z x) c none ^^
        test d (s.eval z x) (j.eval z x) c w) := by
  rw [localBit, eval_header, hN, hu, Boot.localExpr]
  apply header_congr
  intro t p q i k
  rw [eval_relative, eval_candidate _ _ _ _ _ _ _ _ p q hn c
    (by simp only [Expr.eval_wk]; exact hN) (by simp only [Expr.eval_wk]; exact hc)]
  simp only [test, raw_none, Expr.eval_wk]
  rw [← hl]
  rfl

#print axioms eval_candidate
#print axioms eval_localBit

end CCV.SeedCursor
