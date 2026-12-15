import CCV.MixedInput.Base

namespace CCV.MixedInput

open Model Words Sharing Encoding Encoding.Extra Encoding.Extra.Mixed

variable {m n N i : Nat} {b : Data m n N} {ds : Rows n N}

/-- Both costs depend only on the tag, including for a permutation record. -/
private def tagCost : Nat → Nat × Bool
  | 1 | 2 | 3 | 8 | 9 | 10 => (3, false)
  | 6 | 14 => (7, true)
  | 7 | 13 => (17, true)
  | 11 => (8, true)
  | 12 => (1, false)
  | 15 => (16, true)
  | _ => (0, false)

private theorem tagCost_code (g : Gate N) :
    tagCost (code g).tag = (Lift.Mixed.rows g, Lift.Mixed.fee g) := by
  cases g with
  | load u => cases u <;> rfl
  | const c => cases c <;> rfl
  | _ => rfl

private def costBit (m n N j : Nat) (f : Nat × Bool → Bool) : Expr :=
  mux m (size m n N) ((N+5)*j) fun t => .lit (f (tagCost t))

private theorem costBit_eval (h : Reads b ds) (j : Fin n) (f : Nat × Bool → Bool) :
    (costBit m n N j.val f).eval b.env = f (Lift.Mixed.rows (ds j), Lift.Mixed.fee (ds j)) := by
  have ht : b.field ((N+5)*j.val) = (code (ds j)).tag := by
    simpa only [record, Record.read, Nat.zero_add] using congrArg Record.tag (h j).1
  rw [costBit, eval_mux b, Expr.eval, ht, tagCost_code]

private theorem costBit_depth (m n N j : Nat) (f : Nat × Bool → Bool) :
    (costBit m n N j f).depth ≤ 2 * size m n N + 2 := by
  unfold costBit
  exact Nat.le_trans (depth_mux (d := 0) _ _ _ (fun _ => Nat.le_refl 0))
    (Nat.le_of_eq (Nat.zero_add _))

/-- Adjacent thresholds work even when the query exceeds the counter capacity. -/
private def exactly (h t k : Nat) (f : Nat → Expr) : Expr :=
  match k with
  | 0 => Counter.fits h t 0 f
  | k+1 => .and (Counter.fits h t (k+1) f) (.not (Counter.fits h t k f))

private theorem exactly_eval {t h : Nat} (ρ : Env) (ht : t ≤ 2^h) (k : Nat) (f : Nat → Expr) :
    (exactly h t k f).eval ρ = true ↔ Counter.ones ρ t f = k := by
  cases k <;> simp only [exactly, Expr.eval, Bool.and_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, Counter.eval_fits ρ ht] <;> omega

private theorem exactly_depth {t d : Nat} {f : Nat → Expr} (h k : Nat)
    (hf : ∀ j, j < t → (f j).depth ≤ d) : (exactly h t k f).depth ≤ d + h*10 + 10 := by
  cases k with
  | zero => exact Nat.le_trans (Counter.depth_fits h 0 hf) (by omega)
  | succ k =>
    have := Counter.depth_fits h k hf
    have := Counter.depth_fits h (k+1) hf
    simp only [exactly, Expr.depth]
    omega

private def feeBit (m n N j : Nat) : Expr := costBit m n N j Prod.snd

private theorem fee_count (h : Reads b ds) (hi : i ≤ n) :
    Counter.ones b.env i (feeBit m n N) = ((List.ofFn ds).take i).countP Lift.Mixed.fee := by
  induction i with
  | zero => simp [Counter.ones]
  | succ i ih =>
    rw [Counter.ones, ih (by omega), feeBit, costBit_eval h ⟨i, hi⟩,
      List.take_succ_eq_append_getElem (by rw [List.length_ofFn]; exact hi),
      List.countP_append, List.getElem_ofFn]
    cases e : Lift.Mixed.fee (ds ⟨i, hi⟩) <;> simp [e]

def paid (m n N i k : Nat) : Expr := exactly (size m n N) i k (feeBit m n N)

theorem paid_eval (h : Reads b ds) (hi : i ≤ n) (k : Nat) :
    (paid m n N i k).eval b.env = true ↔ ((List.ofFn ds).take i).countP Lift.Mixed.fee = k := by
  have := (size_bounds m n N).1
  rw [paid, exactly_eval b.env (by omega), fee_count h hi]

theorem paid_depth (m n N i k : Nat) : (paid m n N i k).depth ≤ short m n N := by
  unfold paid short
  refine Nat.le_trans (exactly_depth _ _ (d := 2 * size m n N + 2) ?_) (by omega)
  exact fun j _ => costBit_depth m n N j Prod.snd

/-- The first `rows g` positions in a block of 17 contribute one each. -/
private def occupied (m n N j : Nat) : Expr :=
  costBit m n N (j / 17) fun c => decide (j % 17 < c.1)

private theorem block_count (h : Reads b ds) (j : Fin n) (t : Nat) (ht : t ≤ 17) :
    Counter.ones b.env t (fun r => occupied m n N (17*j.val+r)) =
      min t (Lift.Mixed.rows (ds j)) := by
  induction t with
  | zero => simp [Counter.ones]
  | succ t ih =>
    rw [Counter.ones, ih (by omega), occupied, show (17*j.val+t) / 17 = j.val by omega,
      costBit_eval h j, show (17*j.val+t) % 17 = t by omega]
    by_cases he : t < Lift.Mixed.rows (ds j) <;> simp [he] <;> omega

private theorem prefix_count (h : Reads b ds) (hi : i ≤ n) (x : Env) :
    Counter.ones b.env (17*i) (occupied m n N) =
      (Lift.Mixed.net x ((List.ofFn ds).take i)).rows.length := by
  rw [Lift.Mixed.row_count]
  induction i with
  | zero => simp [Counter.ones]
  | succ i ih =>
    have hr : Lift.Mixed.rows (ds ⟨i, hi⟩) ≤ 17 := by
      rw [← Lift.Mixed.size_eq x]
      exact Lift.Mixed.size_le _ _
    rw [Nat.mul_succ, Counter.ones_add, ih (by omega), block_count h ⟨i, hi⟩ 17 (by decide),
      Nat.min_eq_right hr, List.take_succ_eq_append_getElem (by rw [List.length_ofFn]; exact hi),
      List.getElem_ofFn, List.map_append, List.sum_append]
    simp

def start : Starts := fun m n N i k => exactly (size m n N + 4) (17*i) k (occupied m n N)

theorem start_eval (h : Reads b ds) (hi : i ≤ n) (x : Env) (k : Nat) :
    (start m n N i k).eval b.env = true ↔
      (Lift.Mixed.net x ((List.ofFn ds).take i)).rows.length = k := by
  have ht : 17*i ≤ 2^(size m n N + 4) := by
    rw [Nat.pow_add]
    have := (size_bounds m n N).1
    omega
  rw [start, exactly_eval b.env ht, prefix_count h hi x]

theorem start_depth (m n N i k : Nat) : (start m n N i k).depth ≤ short m n N := by
  unfold start short
  refine Nat.le_trans (exactly_depth _ _ (d := 2 * size m n N + 2) ?_) (by omega)
  exact fun j _ => costBit_depth m n N (j / 17) (fun c => decide (j % 17 < c.1))

theorem start_law : StartLaw start where
  eval := start_eval
  depth := start_depth

#print axioms paid_eval
#print axioms paid_depth
#print axioms start_eval
#print axioms start_depth
#print axioms start_law

end CCV.MixedInput
