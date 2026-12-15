import CCV.RowLayout.AliasPorts

namespace CCV.RowLayout
open Model Words Sharing Lift.Scalar

variable {s : Starts} {t : Table} {w n m i q : Nat} {ρ x : Env} {gs : List BGate}

/-- A vacant slot cannot denote a row. Guard subtraction so that a large
    offset cannot spuriously select a block starting at zero. -/
private def atOffset (s : Starts) (w n m i r : Nat) : Option Nat → Expr
  | none => .lit false
  | some d => if d ≤ r then s w n m i (r - d) else .lit false

private theorem atOffset_eval (hs : StartLaw s) (a : Raw w n m ρ x gs) (hi : i ≤ n)
    (r : Nat) (o : Option Nat) :
    (atOffset s w n m i r o).eval ρ = true ↔
      o.map ((net x (gs.take i)).rows.length + ·) = some r := by
  cases o with
  | none => simp [atOffset, Expr.eval]
  | some d =>
    simp only [atOffset, Option.map_some, Option.some.injEq]
    split
    · rw [hs.eval a hi]
      omega
    · simp only [Expr.eval, Bool.false_eq_true, false_iff]
      omega

private def direct (s : Starts) (w n m : Nat) : Table := fun q r =>
  Encoding.atRow w n m (q / 2) fun g => atOffset s w n m (q / 2) r (aliasOffset q g)

private theorem direct_eval (hs : StartLaw s) (a : Raw w n m ρ x gs)
    (hq : q < 2*n) (hf : hop gs q = q) (r : Nat) :
    (direct s w n m q r).eval ρ = true ↔ (net x gs).ports.out q = some r := by
  have e := List.getElem?_eq_getElem (l := gs) (i := q / 2) (by rw [a.parsed.length]; omega)
  rw [direct, a.parsed.eval_atRow e, fixed_out x a.legal e hf]
  exact atOffset_eval hs a (by omega) r _

private theorem direct_depth (hs : StartLaw s) (w n m : Nat) (hq : q < 2*n) (r : Nat) :
    (direct s w n m q r).depth ≤ short w n m + 2 * Encoding.height w n m + 4 := by
  unfold direct
  refine Nat.le_trans (Encoding.depth_atRow (d := short w n m) ?_) ?_
  · intro g
    cases aliasOffset q g with
    | none => exact Nat.zero_le _
    | some d =>
      rw [atOffset]
      split
      · exact hs.depth (by omega) _
      · exact Nat.zero_le _
  · unfold short
    omega

/-- Select the direct address of the unique terminal slot. -/
def finish (s : Starts) (w n m : Nat) (t : Table) : Table := fun p r =>
  Encoding.anyTree (2*n) fun q => .and (t p q) (direct s w n m q r)

theorem finish_eval (hs : StartLaw s) (a : Raw w n m ρ x gs)
    (ht : Hot (2*n) ρ t (jump (Encoding.height w n m) (hop gs))) :
    Ports n ρ (finish s w n m t) (net x gs).ports.out := by
  intro p hp r _
  obtain ⟨hq, hf⟩ := hop_terminal a hp
  rw [jump_out x a.legal (Encoding.height w n m) p, ← direct_eval hs a hq hf r]
  simp only [finish, Encoding.eval_anyTree, Expr.eval, Bool.and_eq_true]
  constructor
  · rintro ⟨j, hj, h, hv⟩
    rwa [(ht p hp j hj).mp h]
  · exact fun h => ⟨_, hq, (ht p hp _ hq).mpr rfl, h⟩

theorem finish_depth (hs : StartLaw s) (ht : ∀ p r, (t p r).depth ≤ 0) (w n m p r : Nat) :
    (finish s w n m t p r).depth ≤ wide w n m := by
  have hn : 2*n ≤ 2 ^ Encoding.height w n m := by
    have := Encoding.height_spec w n m
    omega
  unfold finish
  refine Nat.le_trans (Encoding.depth_anyTree_of_le
    (d := short w n m + 2 * Encoding.height w n m + 5) hn ?_) ?_
  · intro q hq
    have := ht p q
    have := direct_depth hs w n m hq r
    rw [Expr.depth]
    omega
  · unfold short wide
    omega

#print axioms finish_eval
#print axioms finish_depth

end CCV.RowLayout
