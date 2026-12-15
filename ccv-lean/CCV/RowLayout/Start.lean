import CCV.RowLayout.Base

namespace CCV.RowLayout

open Model Words Sharing Lift.Scalar Encoding

variable {w n m i : Nat} {ρ : Env} {gs : List BGate} {g : BGate}

/-- Comparators occupy the entire block; a unary row occupies just its first slot. -/
private def occupied (w n m j : Nat) : Expr :=
  atRow w n m (j / 11) fun g => .lit (g.isCmp || (decide (j % 11 = 0) && unaryRow g))

private theorem block_count (a : Parsed w n m ρ gs) (e : gs[i]? = some g)
    (r : Nat) (hr : r < 11) :
    Counter.ones ρ (r+1) (fun j => occupied w n m (11*i+j)) =
      (unaryRow g).toNat + (r+1) * g.isCmp.toNat := by
  have bit (j : Nat) (hj : j < 11) : (occupied w n m (11*i+j)).eval ρ =
      (g.isCmp || (decide (j = 0) && unaryRow g)) := by
    rw [occupied, show (11*i+j) / 11 = i by omega, a.eval_atRow e, Expr.eval,
      show (11*i+j) % 11 = j by omega]
  induction r with
  | zero =>
    rw [Counter.ones, Counter.ones, bit 0 (by decide)]
    cases g <;> rfl
  | succ r ih =>
    rw [Counter.ones, ih (by omega), bit (r+1) hr]
    simp [Nat.succ_mul, Nat.add_assoc]

private theorem prefix_count (a : Parsed w n m ρ gs) (hi : i ≤ n) (x : Env) :
    Counter.ones ρ (11*i) (occupied w n m) = (net x (gs.take i)).rows.length := by
  rw [row_count]
  induction i with
  | zero => simp [Counter.ones]
  | succ i ih =>
    have h : i < gs.length := by rwa [a.length]
    have last := block_count a (List.getElem?_eq_getElem h) 10 (by decide)
    rw [Nat.mul_succ, Counter.ones_add, ih (by omega), last,
      List.take_succ_eq_append_getElem h, List.countP_append, List.countP_append]
    cases gs[i] <;> simp [unaryRow, BGate.isCmp] <;> omega

private def startLE (w n m i k : Nat) : Expr :=
  Counter.fits (height w n m + 3) (11*i) k (occupied w n m)

private theorem startLE_eval (a : Parsed w n m ρ gs) (hi : i ≤ n) (x : Env) (k : Nat) :
    (startLE w n m i k).eval ρ = true ↔ (net x (gs.take i)).rows.length ≤ k := by
  have hb : 11*i ≤ 2 ^ (height w n m + 3) := by
    rw [Nat.pow_add]
    have := height_spec w n m
    omega
  rw [startLE, Counter.eval_fits ρ hb, prefix_count a hi x]

private theorem startLE_depth (w n m i k : Nat) :
    (startLE w n m i k).depth ≤ 13 * height w n m + 45 := by
  have bits (j : Nat) (_ : j < 11*i) : (occupied w n m j).depth ≤ 3 * height w n m + 7 := by
    unfold occupied
    refine Nat.le_trans (depth_atRow (d := 0) (fun _ => Nat.le_refl 0)) ?_
    omega
  exact Nat.le_trans (Counter.depth_fits (height w n m + 3) k bits) (by omega)

/-- Exact prefix length by adjacent thresholds, with no upper bound on the query. -/
def start : Starts := fun w n m i k =>
  match k with
  | 0 => startLE w n m i 0
  | k+1 => .and (startLE w n m i (k+1)) (.not (startLE w n m i k))

theorem start_eval (a : Parsed w n m ρ gs) (hi : i ≤ n) (x : Env) (k : Nat) :
    (start w n m i k).eval ρ = true ↔ (net x (gs.take i)).rows.length = k := by
  cases k <;> simp only [start, Expr.eval, Bool.and_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, startLE_eval a hi x] <;> omega

theorem start_depth (w n m i k : Nat) : (start w n m i k).depth ≤ 13 * height w n m + 47 := by
  cases k with
  | zero => exact Nat.le_trans (startLE_depth w n m i 0) (by omega)
  | succ k =>
    have := startLE_depth w n m i k
    have := startLE_depth w n m i (k+1)
    simp only [start, Expr.depth]
    omega

theorem start_law : StartLaw start where
  eval := fun {w n m ρ x gs i} a hi k => start_eval a.parsed hi x k
  depth := fun {w n m i} _ k => Nat.le_trans (start_depth w n m i k) (by unfold short; omega)

#print axioms start_eval
#print axioms start_depth
#print axioms start_law

end CCV.RowLayout
