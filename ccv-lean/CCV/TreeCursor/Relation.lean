import CCV.TreeCursor.Mixed

namespace CCV.TreeCursor.Sheet
open Words Sharing Replay

/-- Independent relation semantics: row-major input repeated modulo its
    length, followed by relational squaring over the first `2*n` indices. -/
def power (w n m : Nat) (ρ : Env) : Nat → Nat → Nat → Prop
  | 0, p, q =>
    let L := RowLayout.inputs w n m
    let a := (p * RowLayout.pitch n + q) % L
    a < L ∧ ρ a = true
  | t+1, p, q => ∃ r, r < 2*n ∧ power w n m ρ t p r ∧ power w n m ρ t r q

def bit (w n m : Nat) (ρ : Env) (p q : Nat) : Prop :=
  ∃ r, r < 11*n ∧ power w n m ρ (Encoding.height w n m + 1) p r ∧
    RowLayout.optionBit q (some r) = true

def state (w n m : Nat) := RowLayout.state w n m (mixed w n m)

variable {w n m t p q : Nat}

theorem power_iff (ρ : Env) (ht : t < Encoding.height w n m + 2)
    (hp : p < RowLayout.bands n) (hq : q < RowLayout.pitch n) :
    state w n m ρ (t+1) (RowLayout.reg w n m t p q) = true ↔ power w n m ρ t p q := by
  unfold state
  induction t generalizing p q with
  | zero =>
    rw [RowLayout.state_get _ _ _ _ _ hp hq, mixed, ite_eq_left ht, body, ite_eq_left rfl,
      Expr.eval, power, RowLayout.index, RowLayout.state, RowLayout.truncate, RowLayout.offset,
      Nat.zero_mul, Nat.add_zero, Layers.run]
    split
    · next h => exact ⟨fun e => ⟨h, e⟩, fun e => e.2⟩
    · next h => exact ⟨(fun e => by cases e), fun e => False.elim (h e.1)⟩
  | succ t ih =>
    rw [RowLayout.state_get _ _ _ _ _ hp hq, mixed, ite_eq_left ht, body,
      ite_eq_right (Nat.succ_ne_zero _), RowLayout.compose, Encoding.eval_anyTree, power]
    have hr (r : Nat) (h : r < 2*n) : r < RowLayout.bands n ∧ r < RowLayout.pitch n := by
      have := (RowLayout.pitch_bounds n).1
      unfold RowLayout.bands
      omega
    have hk : t < Encoding.height w n m + 2 := by omega
    simp only [RowLayout.prev, Nat.add_sub_cancel, Expr.eval, Bool.and_eq_true]
    constructor
    · rintro ⟨r, h, hl, he⟩
      exact ⟨r, h, (ih hk hp (hr r h).2).mp hl, (ih hk (hr r h).1 hq).mp he⟩
    · rintro ⟨r, h, hl, he⟩
      exact ⟨r, h, (ih hk hp (hr r h).2).mpr hl, (ih hk (hr r h).1 hq).mpr he⟩

theorem bit_iff (w m : Nat) (ρ : Env) (hp : p < 2*n) (hq : q < RowLayout.pitch n) :
    state w n m ρ (RowLayout.steps w n m)
      (RowLayout.reg w n m (Encoding.height w n m + 2) (11*n+p) q) = true ↔ bit w n m ρ p q := by
  have hb : 11*n+p < RowLayout.bands n := by unfold RowLayout.bands; omega
  have row : p < RowLayout.bands n := by omega
  rw [state, RowLayout.steps, RowLayout.state_get _ _ _ _ _ hb hq, mixed,
    ite_eq_right (Nat.lt_irrefl _), Nat.add_sub_cancel_left, RowLayout.portExpr,
    Encoding.eval_anyTree, bit]
  simp only [RowLayout.prev, Expr.eval, Bool.and_eq_true]
  have e (r : Nat) (h : r < 11*n) := power_iff (w := w) (m := m) (t := Encoding.height w n m + 1)
    ρ (Nat.lt_succ_self _) row (Nat.lt_trans h (RowLayout.pitch_bounds n).1)
  constructor
  · rintro ⟨r, h, hl, he⟩; exact ⟨r, h, (e r h).mp hl, he⟩
  · rintro ⟨r, h, hl, he⟩; exact ⟨r, h, (e r h).mpr hl, he⟩

theorem readout (w m : Nat) (xs : List Bool) (hp : p < 2*n) (hq : q < RowLayout.pitch n) :
    let a := RowLayout.sheet w n m (mixed w n m)
    let C := a.dag (RowLayout.steps w n m)
    let i := RowLayout.address w n m (11*n+p) q
    i < C.size ∧ (C.eval xs i = true ↔ bit w n m (inputEnv xs) p q) ∧
      C.depth i ≤ RowLayout.depth w n m := by
  intro a C i
  let t := Encoding.height w n m + 2
  let j := RowLayout.reg w n m t (11*n+p) q
  have hj : j < a.count (RowLayout.steps w n m) :=
    RowLayout.reg_lt w m t (by unfold RowLayout.bands; omega) hq
  have addr : a.wire a.inputs id j = i :=
    a.wire_row a.inputs id t (RowLayout.index n (11*n+p) q)
  have e := a.correct (mixed_valid w n m) xs hj
  dsimp only at e
  rw [addr] at e
  refine ⟨e.1, ?_, e.2.2⟩
  have b := bit_iff w m (inputEnv xs) hp hq
  rw [state, RowLayout.state, RowLayout.truncate, ite_eq_left (by exact hj)] at b
  rw [e.2.1]
  exact b

#print axioms power_iff
#print axioms bit_iff
#print axioms readout

end CCV.TreeCursor.Sheet
