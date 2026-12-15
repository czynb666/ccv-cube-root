import CCV.MixedCursor.Tree

namespace CCV.TermCursor
open BuildCursor IndexExpr MixedDigits

set_option autoImplicit false

/-- Prepend a low path digit. Only a sum (opcode 8) rejects an oversized index. -/
def child (e : Path.Sym 1) (t : E) : Path.Sym 1 := fun N D p =>
  let digit := (Form.ofExpr t).least (Form.ofExpr (N-1))
  let tag : E := .iteLt t N 0 (e N 0 0)
  .iteLt tag 8 (e N (D+1) (p*N + digit.term)) (Path.atom 0 N D p)

private theorem child_clipped {n : Nat} (hn : 3 ≤ n) (x : Term n) (j : Nat) :
    x.child j = if (if j < n then 0 else Path.opcode x) < 8 then
      x.child (min j (n-1)) else .zero := by
  by_cases hj : j < n
  · rw [ite_eq_left hj, ite_eq_left (by decide), Nat.min_eq_left (by omega)]
  rw [ite_eq_right hj, Nat.min_eq_right (by omega)]
  have hj0 : j ≠ 0 := by omega
  have hn0 : n-1 ≠ 0 := by omega
  cases x <;> simp [Path.opcode, Term.child, hj, hj0, hn0]

theorem child_reads {z i n : Nat} {e : Path.Sym 1} {x : Term n} (hn : 3 ≤ n)
    (he : Path.Reads z (arg i) e x) (t : E) :
    Path.Reads z (arg i) (child e t) (x.child (val z i t)) := by
  intro N D p hN
  let digit := (Form.ofExpr t).least (Form.ofExpr (N-1))
  have hd : val z i digit.term = min (val z i t) (n-1) := by
    refine (digit.spec z (arg i)).trans ?_
    change min (val z i t) (N.eval z (arg i) - 1) = _
    rw [hN]
  obtain ⟨hq, hr⟩ := Sharing.lane_unpack (val z i p) (show min (val z i t) (n-1) < n by omega)
  rw [child, Expr.eval, Expr.eval, he N 0 0 hN, he N (D+1) _ hN, Path.zero (n := n) N D p hN]
  change (if (if val z i t < val z i N then 0 else Path.opcode x) < 8 then
      Path.opcode (Path.walk x (val z i D+1) (val z i p * val z i N + val z i digit.term))
    else Path.opcode (Path.walk (Term.zero : Term n) (val z i D) (val z i p))) = _
  rw [show val z i N = n from hN, hd, Path.walk, hr, hq, child_clipped hn x (val z i t)]
  split
  · rfl
  · split <;> rfl

#print axioms child_reads
end CCV.TermCursor
