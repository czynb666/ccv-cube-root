import CCV.MixedInput.Input
import CCV.MixedInput.Aliases

namespace CCV.MixedInput
open Model Words Sharing Encoding.Extra Encoding.Extra.Mixed

variable {m n N p : Nat} {b : Data m n N} {ρ : Env} {ds : Rows n N}
  {t : RowLayout.Table}

/-- The five header fields determine the gate up to the atom permutation.
    Only use this selector for branches insensitive to that table. -/
private def byHeader (m n N i : Nat) (f : Gate N → Expr) : Expr :=
  header m n N i fun r => f (if r.tag = 12 then .perm id r.p else r.parse.getD .pad)

private theorem byHeader_eval (a : Matches b ρ) (h : Reads b ds) {i : Nat} (hi : i < n)
    (f : Gate N → Expr) (hf : ∀ (σ : Fin N → Fin N) u, f (.perm id u) = f (.perm σ u)) :
    (byHeader m n N i f).eval ρ = (f (ds ⟨i,hi⟩)).eval ρ := by
  rw [byHeader, a.eval_header ⟨i,hi⟩, (h ⟨i,hi⟩).1]
  apply congrArg (Expr.eval ρ)
  cases ds ⟨i,hi⟩ with
  | perm σ u => exact hf σ u
  | const v => cases v <;> rfl
  | load v => cases v <;> simp [code, blank, Record.parse]
  | pack | split => simp [code, blank, Record.parse]
  | _ => rfl

private theorem byHeader_depth {d : Nat} {f : Gate N → Expr} (m n i : Nat)
    (hf : ∀ g, (f g).depth ≤ d) :
    (byHeader m n N i f).depth ≤ d + (10 * size m n N + 10) :=
  depth_header m n i (fun _ => hf _)

/-- The first slot of a copy points to its source. Every other slot points to itself. -/
def seed (m n N : Nat) : RowLayout.Table := fun p q =>
  byHeader m n N (p / 2) fun g => .lit (decide ((copyRef p g).getD p = q))

theorem seed_eval (a : Matches b ρ) (h : Reads b ds) :
    RowLayout.Hot (2*n) ρ (seed m n N) (hop (List.ofFn ds)) := by
  intro p hp q _
  have hi : p / 2 < n := by omega
  rw [seed, byHeader_eval a h hi _ (fun _ _ => rfl), Expr.eval, decide_eq_true_eq,
    hop, List.getElem?_ofFn, dite_eq_left hi, Option.bind_some]

theorem seed_depth_bound (m n N p q : Nat) :
    (seed m n N p q).depth ≤ 10 * size m n N + 10 := by
  unfold seed
  exact Nat.le_trans (byHeader_depth (d := 0) _ _ _ (fun _ => Nat.le_refl 0))
    (Nat.le_of_eq (Nat.zero_add _))

theorem seed_depth (m n N p q : Nat) : (seed m n N p q).depth ≤ wide m n N :=
  Nat.le_trans (seed_depth_bound m n N p q) (by unfold wide; omega)

private def directBit (m n N q : Nat) (k : Kind) : Expr :=
  byHeader m n N (q / 2) fun g => .lit (decide (directKind q g = some k))

private theorem directBit_eval (a : Matches b ρ) (h : Reads b ds) {q : Nat}
    (hi : q / 2 < n) (k : Kind) : (directBit m n N q k).eval ρ = true ↔
      directKind q (ds ⟨q / 2,hi⟩) = some k := by
  rw [directBit, byHeader_eval a h hi _ (fun _ _ => rfl), Expr.eval, decide_eq_true_eq]

private theorem directBit_depth (m n N q : Nat) (k : Kind) :
    (directBit m n N q k).depth ≤ 10 * size m n N + 10 := by
  unfold directBit
  exact Nat.le_trans (byHeader_depth (d := 0) _ _ _ (fun _ => Nat.le_refl 0))
    (Nat.le_of_eq (Nat.zero_add _))

/-- Select the kind of the terminal slot, leaving both bits false at a vacant slot. -/
def kindBit (m n N : Nat) (t : RowLayout.Table) (p : Nat) (k : Kind) : Expr :=
  Encoding.anyTree (2*n) fun q => .and (t p q) (directBit m n N q k)

theorem kindBit_eval (a : Matches b ρ) (h : Reads b ds) (hl : LinearRows ds)
    (ht : RowLayout.Hot (2*n) ρ t (RowLayout.jump (size m n N) (hop (List.ofFn ds))))
    (hp : p < 2*n) (k : Kind) :
    (kindBit m n N t p k).eval ρ = true ↔ (kindsOf (List.ofFn ds)).out p = some k := by
  let q := RowLayout.jump (size m n N) (hop (List.ofFn ds)) p
  obtain ⟨hq, hf⟩ := hop_terminal m hl hp
  have hi : q / 2 < n := by unfold q; omega
  have e : (List.ofFn ds)[q / 2]? = some (ds ⟨q / 2,hi⟩) := by
    rw [List.getElem?_ofFn, dite_eq_left hi]
  rw [kind_jump hl (size m n N) p, kind_terminal hl hq hf e, ← directBit_eval a h hi k]
  simp only [kindBit, Encoding.eval_anyTree, Expr.eval, Bool.and_eq_true]
  constructor
  · rintro ⟨j, hj, hm, hv⟩
    have he : q = j := (ht p hp j hj).mp hm
    rwa [he]
  · exact fun hv => ⟨_, hq, (ht p hp _ hq).mpr rfl, hv⟩

theorem kindBit_depth_bound (ht : ∀ p q, (t p q).depth ≤ 0) (m n N p : Nat) (k : Kind) :
    (kindBit m n N t p k).depth ≤ 11 * size m n N + 11 := by
  have := (size_bounds m n N).1
  unfold kindBit
  refine Nat.le_trans (Encoding.depth_anyTree_of_le (d := 10 * size m n N + 11)
    (show 2*n ≤ 2 ^ size m n N by omega) ?_) (by omega)
  intro q _
  rw [Expr.depth]
  exact Nat.succ_le_succ (Nat.max_le.mpr ⟨Nat.le_trans (ht p q) (Nat.zero_le _),
    directBit_depth m n N q k⟩)

theorem kindBit_depth (ht : ∀ p q, (t p q).depth ≤ 0) (m n N p : Nat) (k : Kind) :
    (kindBit m n N t p k).depth ≤ wide m n N :=
  Nat.le_trans (kindBit_depth_bound ht m n N p k) (by unfold wide; omega)

/-- A copy or a drop accepts either kind, but never a vacant slot. -/
private def acceptsKind (bits : Kind → Expr) : Option Kind → Expr
  | none => .or (bits .bit) (bits .plane)
  | some k => bits k

private theorem acceptsKind_eval {bits : Kind → Expr} {v : Option Kind}
    (hb : ∀ k, (bits k).eval ρ = true ↔ v = some k) (e : Option Kind) :
    (acceptsKind bits e).eval ρ = true ↔ v.isSome ∧ (e = none ∨ v = e) := by
  cases e with
  | none =>
    rw [acceptsKind, Expr.eval, Bool.or_eq_true, hb, hb]
    rcases v with _ | (_ | _) <;> simp
  | some k =>
    rw [acceptsKind, hb]
    cases v <;> simp

private def rowSlots (bits : Nat → Kind → Expr) (g : Gate N) : Expr :=
  allFin g.refs.length fun j => acceptsKind (bits g.refs[j.val]) g.expected

private theorem rowSlots_eval {bits : Nat → Kind → Expr} {v : Nat → Option Kind} {g : Gate N}
    (hb : ∀ p ∈ g.refs, ∀ k, (bits p k).eval ρ = true ↔ v p = some k) :
    (rowSlots bits g).eval ρ = true ↔ g.inputsOK v := by
  rw [rowSlots, eval_allFin]
  constructor
  · intro hw p hp
    apply (acceptsKind_eval (hb p hp) g.expected).mp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    exact hw ⟨j,hj⟩
  · intro hw j
    have hp : g.refs[j.val] ∈ g.refs := List.getElem_mem j.isLt
    exact (acceptsKind_eval (hb _ hp) g.expected).mpr (hw _ hp)

private theorem rowSlots_depth {bits : Nat → Kind → Expr} {d : Nat}
    (hb : ∀ p k, (bits p k).depth ≤ d) (g : Gate N) : (rowSlots bits g).depth ≤ d + 2 := by
  have hn : g.refs.length ≤ 2^1 := by cases g <;> simp [Gate.refs]
  unfold rowSlots
  apply depth_allFin (d := d + 1) hn
  intro j
  cases g.expected with
  | none =>
    rw [acceptsKind, Expr.depth]
    exact Nat.succ_le_succ (Nat.max_le.mpr ⟨hb _ _, hb _ _⟩)
  | some k => exact Nat.le.step (hb _ k)

def slotsTest (m n N : Nat) (t : RowLayout.Table) : Expr :=
  allFin n fun i => byHeader m n N i.val (rowSlots (kindBit m n N t))

theorem slotsTest_eval (a : Matches b ρ) (h : Reads b ds) (hl : LinearRows ds)
    (ht : RowLayout.Hot (2*n) ρ t (RowLayout.jump (size m n N) (hop (List.ofFn ds)))) :
    (slotsTest m n N t).eval ρ = true ↔ SlotKinds ds := by
  rw [slotsTest, eval_allFin, slots_iff hl]
  apply forall_congr'
  intro i
  rw [byHeader_eval a h i.isLt _ (fun _ _ => rfl)]
  apply rowSlots_eval
  intro p hp k
  have := (hl i).1.2 p hp
  exact kindBit_eval a h hl ht (by omega) k

theorem slotsTest_depth_bound (ht : ∀ p q, (t p q).depth ≤ 0) (m n N : Nat) :
    (slotsTest m n N t).depth ≤ 22 * size m n N + 23 := by
  have := (size_bounds m n N).1
  unfold slotsTest
  refine Nat.le_trans (depth_allFin (show n ≤ 2^size m n N by omega) (fun i =>
    byHeader_depth m n i.val (rowSlots_depth (N := N) (kindBit_depth_bound ht m n N)))) ?_
  omega

theorem slotsTest_depth (ht : ∀ p q, (t p q).depth ≤ 0) (m n N : Nat) :
    (slotsTest m n N t).depth ≤ wide m n N :=
  Nat.le_trans (slotsTest_depth_bound ht m n N) (by unfold wide; omega)

#print axioms seed_eval
#print axioms seed_depth
#print axioms kindBit_eval
#print axioms kindBit_depth
#print axioms slotsTest_eval
#print axioms slotsTest_depth

end CCV.MixedInput
