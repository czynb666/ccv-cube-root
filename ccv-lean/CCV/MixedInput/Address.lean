import CCV.MixedInput.Input
import CCV.MixedInput.Aliases
import CCV.MixedInput.AddressPorts

namespace CCV.MixedInput
open Model Words Sharing Encoding.Extra Encoding.Extra.Mixed

variable {m n N i p q : Nat} {b : Data m n N} {ρ : Env} {ds : Rows n N}
  {s : Starts} {t : RowLayout.Table}

/-- A missing root or a negative candidate start cannot select a row. -/
private def atOffset (s : Starts) (m n N i r : Nat) : Option Nat → Expr
  | none => .lit false
  | some d => if d ≤ r then s m n N i (r - d) else .lit false

private theorem atOffset_eval (hs : StartLaw s) (h : Reads b ds) (hi : i ≤ n)
    (r : Nat) (o : Option Nat) :
    (atOffset s m n N i r o).eval b.env = true ↔
      o.map ((Lift.Mixed.net b.input ((List.ofFn ds).take i)).rows.length + ·) = some r := by
  cases o with
  | none => simp [atOffset, Expr.eval]
  | some d =>
    simp only [atOffset, Option.map_some, Option.some.injEq]
    split
    · rw [hs.eval h hi b.input]
      omega
    · simp only [Expr.eval, Bool.false_eq_true, false_iff]
      omega

/-- Only field zero is needed. The start test and tag selector read the
    original input, whereas the jump table lives in the shared layers. -/
private def directAddress (s : Starts) (m n N q r : Nat) : Expr :=
  isolate m n N (mux m (size m n N) ((N+5)*(q / 2)) fun tag =>
    atOffset s m n N (q / 2) r (addressOffset q tag))

private theorem directAddress_eval (hs : StartLaw s) (a : Matches b ρ) (h : Reads b ds)
    (hw : WellTyped (List.ofFn ds)) (hq : q < 2*n) (hf : hop (List.ofFn ds) q = q) (r : Nat) :
    (directAddress s m n N q r).eval ρ = true ↔
      (Lift.Mixed.net b.input (List.ofFn ds)).ports.out q = some r := by
  let j : Fin n := ⟨q / 2, by omega⟩
  have e : (List.ofFn ds)[q / 2]? = some (ds j) := by simp [j, j.isLt]
  have tag : b.field ((N+5)*(q / 2)) = (code (ds j)).tag := by
    simpa only [record, Record.read, Nat.zero_add] using congrArg Record.tag (h j).1
  rw [directAddress, a.eval_isolate, eval_mux b, tag, address_fixed b.input hw e hf]
  exact atOffset_eval hs h (by omega) r _

private theorem directAddress_depth (hs : StartLaw s) (m n N q r : Nat) :
    (directAddress s m n N q r).depth ≤ short m n N + (2 * size m n N + 2) := by
  rw [directAddress, depth_isolate]
  apply depth_mux
  intro tag
  cases addressOffset q tag with
  | none => exact Nat.zero_le _
  | some d =>
    rw [atOffset]
    split
    · exact hs.depth _ _ _ _ _
    · exact Nat.zero_le _

/-- Bit of the logical port to arithmetic row relation, including aliases. -/
def address (s : Starts) (m n N : Nat) (t : RowLayout.Table) (p r : Nat) : Expr :=
  Encoding.anyTree (2*n) fun q => .and (t p q) (directAddress s m n N q r)

theorem address_eval (hs : StartLaw s) (a : Matches b ρ) (h : Reads b ds)
    (hw : WellTyped (List.ofFn ds))
    (ht : RowLayout.Hot (2*n) ρ t (RowLayout.jump (size m n N) (hop (List.ofFn ds))))
    (hp : p < 2*n) (r : Nat) : (address s m n N t p r).eval ρ = true ↔
      (Lift.Mixed.net b.input (List.ofFn ds)).ports.out p = some r := by
  obtain ⟨hq, hf⟩ := hop_terminal m ((wellTyped_rows ds).mp hw).2.1 hp
  rw [address_jump b.input hw (size m n N) p, ← directAddress_eval hs a h hw hq hf r]
  simp only [address, Encoding.eval_anyTree, Expr.eval, Bool.and_eq_true]
  constructor
  · rintro ⟨j, hj, he, hv⟩
    rwa [(ht p hp j hj).mp he]
  · exact fun hv => ⟨_, hq, (ht p hp _ hq).mpr rfl, hv⟩

theorem address_depth_bound (hs : StartLaw s) (ht : ∀ p q, (t p q).depth ≤ 0) (m n N p r : Nat) :
    (address s m n N t p r).depth ≤ short m n N + 3 * size m n N + 3 := by
  have := (size_bounds m n N).1
  unfold address
  refine Nat.le_trans (Encoding.depth_anyTree_of_le (d := short m n N + (2 * size m n N + 2) + 1)
    (show 2*n ≤ 2 ^ size m n N by omega) ?_) (by omega)
  intro q _
  rw [Expr.depth]
  exact Nat.succ_le_succ (Nat.max_le.mpr ⟨Nat.le_trans (ht p q) (Nat.zero_le _),
    directAddress_depth hs m n N q r⟩)

theorem address_depth (hs : StartLaw s) (ht : ∀ p q, (t p q).depth ≤ 0) (m n N p r : Nat) :
    (address s m n N t p r).depth ≤ wide m n N :=
  Nat.le_trans (address_depth_bound hs ht m n N p r) (by unfold short wide; omega)

#print axioms address_eval
#print axioms address_depth

end CCV.MixedInput
