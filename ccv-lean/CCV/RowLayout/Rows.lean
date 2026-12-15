import CCV.RowLayout.RowsBlock

namespace CCV.RowLayout

open Model Words Sharing Lift.Scalar Encoding

variable {s : Starts} {t : Table} {w n m i j : Nat} {ρ x : Env} {gs : List BGate}

namespace Rows

/-- A segment contributes only on its own half-open interval. -/
private def probe (k i : Nat) (test : Series.Row → Bool) (rs : Segment) : Bool :=
  decide (k ≤ i) && decide (i-k < rs.length) && test (IntegerValue.program rs (i-k))

private theorem probe_append (rs ss : Segment) (i : Nat) (test : Series.Row → Bool) :
    probe 0 i test (rs ++ ss) = (probe 0 i test rs || probe rs.length i test ss) := by
  by_cases h : i < rs.length
  · have h' : i < rs.length + ss.length := by omega
    simp [probe, h, h', Nat.not_le_of_gt h, IntegerValue.program]
  · have hl := Nat.le_of_not_lt h
    have h' : i < rs.length + ss.length ↔ i - rs.length < ss.length := by omega
    simp [probe, h, h', hl, IntegerValue.program, List.getElem?_append_right hl]

private def record (s : Starts) (w n m : Nat) (t : Table) (i : Nat)
    (test : Series.Row → Bool) (j : Nat) : Expr :=
  lookup n (s w n m j) fun k => atRow w n m j (inspect w n t k (probe k i test))

private theorem record_eval {g : BGate} (hs : StartLaw s) (a : Raw w n m ρ x gs)
    (hp : Ports n ρ t (net x gs).ports.out) (e : gs[j]? = some g)
    (i : Nat) (test : Series.Row → Bool) :
    (record s w n m t i test j).eval ρ =
      probe (net x (gs.take j)).rows.length i test
        (segment x (net x gs).ports.out (net x (gs.take j)).rows.length g) := by
  have hj := row_lt a.parsed.decoded e
  have hk : (net x (gs.take j)).rows.length < 11*n := by
    have h := row_bound x (gs.take j)
    rw [List.length_take] at h
    omega
  rw [record, lookup_eval hk (fun r _ => hs.eval a (Nat.le_of_lt hj) r),
    a.parsed.eval_atRow e, inspect_eval a hp e]

private theorem eval_succ (ρ : Env) (l : Nat) (f : Nat → Expr) :
    (anyTree (l+1) f).eval ρ = ((anyTree l f).eval ρ || (f l).eval ρ) := by
  apply Bool.eq_iff_iff.mpr
  rw [eval_anyTree, Bool.or_eq_true, eval_anyTree]
  constructor
  · rintro ⟨r, hr, h⟩
    by_cases he : r = l
    · exact .inr (he ▸ h)
    · exact .inl ⟨r, by omega, h⟩
  · rintro (⟨r, hr, h⟩ | h)
    · exact ⟨r, by omega, h⟩
    · exact ⟨l, Nat.lt_succ_self l, h⟩

private theorem prefix_eval (hs : StartLaw s) (a : Raw w n m ρ x gs)
    (hp : Ports n ρ t (net x gs).ports.out) (i : Nat) (test : Series.Row → Bool)
    (l : Nat) (hl : l ≤ n) :
    (anyTree l (record s w n m t i test)).eval ρ = probe 0 i test (net x (gs.take l)).rows := by
  induction l with
  | zero =>
    change _ = probe 0 i test []
    apply Bool.eq_iff_iff.mpr
    simp [eval_anyTree, probe]
  | succ l ih =>
    have e := List.getElem?_eq_getElem (l := gs) (show l < gs.length by rwa [a.parsed.length])
    rw [eval_succ, ih (by omega), record_eval hs a hp e, step a e, probe_append]

private def padding (s : Starts) (w n m i : Nat) (test : Series.Row → Bool) : Expr :=
  lookup n (s w n m n) fun k => .lit (decide (k ≤ i) && test .minus)

private theorem padding_eval (hs : StartLaw s) (a : Raw w n m ρ x gs) (hi : i < 11*n)
    (test : Series.Row → Bool) :
    (padding s w n m i test).eval ρ = (decide ((net x gs).rows.length ≤ i) && test .minus) := by
  have last (r : Nat) : (s w n m n r).eval ρ = true ↔ (net x gs).rows.length = r := by
    rw [hs.eval a (Nat.le_refl n) r, List.take_of_length_le (Nat.le_of_eq a.parsed.length)]
  apply Bool.eq_iff_iff.mpr
  simp only [padding, lookup, eval_anyTree, Expr.eval, Bool.and_eq_true, last, decide_eq_true_eq]
  constructor
  · rintro ⟨k, _, rfl, h⟩
    exact h
  · exact fun h => ⟨_, Nat.lt_of_le_of_lt h.1 hi, rfl, h⟩

private theorem record_depth (hs : StartLaw s) (ht : ∀ p r, (t p r).depth ≤ 0)
    (w m i : Nat) (test : Series.Row → Bool) (hj : j < n) :
    (record s w n m t i test j).depth ≤ short w n m + 1 + (height w n m + 3) := by
  refine lookup_depth w n m (hs.depth (Nat.le_of_lt hj)) ?_
  intro k
  refine Nat.le_trans (depth_atRow (inspect_depth ht w n m k (probe k i test))) ?_
  unfold short
  omega

end Rows

open Rows

/-- Query a position of the padded scalar program using only description,
    external and table wires. The test is applied to static row candidates. -/
def rowBit (s : Starts) (w n m : Nat) (t : Table) (i : Nat) (test : Series.Row → Bool) : Expr :=
  .or (anyTree n (record s w n m t i test)) (padding s w n m i test)

theorem rowBit_eval (hs : StartLaw s) (a : Raw w n m ρ x gs)
    (hp : Ports n ρ t (net x gs).ports.out) (hi : i < 11*n) (test : Series.Row → Bool) :
    (rowBit s w n m t i test).eval ρ = test (IntegerValue.program (net x gs).rows i) := by
  rw [rowBit, Expr.eval, prefix_eval hs a hp i test n (Nat.le_refl n),
    List.take_of_length_le (Nat.le_of_eq a.parsed.length), padding_eval hs a hi]
  by_cases h : i < (net x gs).rows.length
  · simp [probe, h, Nat.not_le_of_gt h]
  · have hl := Nat.le_of_not_lt h
    simp [probe, h, hl, IntegerValue.program]

theorem rowBit_depth (hs : StartLaw s) (ht : ∀ p r, (t p r).depth ≤ 0)
    (w n m i : Nat) (test : Series.Row → Bool) :
    (rowBit s w n m t i test).depth ≤ wide w n m := by
  have hh := height_spec w n m
  have h := depth_anyTree_of_le (f := record s w n m t i test) (show n ≤ 2 ^ height w n m by omega)
    (fun _ hj => record_depth hs ht w m i test hj)
  have p : (padding s w n m i test).depth ≤ short w n m + 1 + (height w n m + 3) :=
    lookup_depth w n m (hs.depth (Nat.le_refl n)) (fun _ => Nat.zero_le _)
  rw [rowBit, Expr.depth, wide]
  unfold short at h p
  omega

#print axioms rowBit_eval
#print axioms rowBit_depth

end CCV.RowLayout
