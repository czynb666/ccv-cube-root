import CCV.RowLayout.Base

namespace CCV.RowLayout
open Model Words Sharing

variable {w n m p q : Nat} {ρ x : Env} {gs : List BGate} {g : BGate}

/-- Only the left slot of a copy aliases an older port. -/
def copyRef (p : Nat) : BGate → Option Nat
  | .copy q => if p % 2 = 0 then some q else none
  | _ => none

def hop (gs : List BGate) (p : Nat) : Nat :=
  (gs[p / 2]?.bind (copyRef p)).getD p

theorem hop_row (e : gs[p / 2]? = some g) : hop gs p = (copyRef p g).getD p := by
  rw [hop, e, Option.bind_some]

theorem copyRef_mem (h : copyRef p g = some q) : q ∈ g.refs := by
  cases g <;> simp [copyRef] at h
  simpa [BGate.refs] using h.2.symm

theorem hop_le (h : Encoding.Legal gs) (p : Nat) : hop gs p ≤ p := by
  cases e : gs[p / 2]? with
  | none => simp [hop, e]
  | some g =>
    rw [hop_row e]
    cases hc : copyRef p g with
    | none => exact Nat.le_refl _
    | some q =>
      have := h.ref_lt e (copyRef_mem hc)
      change q ≤ p
      omega

theorem hop_closed (a : Raw w n m ρ x gs) : Closed (2*n) (hop gs) :=
  fun p hp => Nat.lt_of_le_of_lt (hop_le a.legal p) hp

/-- One-hot relation read directly from the encoded records. -/
def seed (w n m : Nat) : Table := fun p q =>
  Encoding.atRow w n m (p / 2) fun g => .lit (decide ((copyRef p g).getD p = q))

theorem seed_eval (a : Raw w n m ρ x gs) : Hot (2*n) ρ (seed w n m) (hop gs) := by
  intro p hp q _
  have e := List.getElem?_eq_getElem (l := gs) (i := p / 2) (by rw [a.parsed.length]; omega)
  rw [seed, a.parsed.eval_atRow e, Expr.eval, decide_eq_true_eq, hop_row e]

theorem seed_depth (w n m p q : Nat) : (seed w n m p q).depth ≤ short w n m := by
  unfold seed short
  refine Nat.le_trans (Encoding.depth_atRow (d := 0) (fun _ => Nat.le_refl _)) ?_
  omega

private theorem jump_stays {f : Nat → Nat} (h : f p = p) (k : Nat) : jump k f p = p := by
  induction k with
  | zero => exact h
  | succ k ih => simp only [jump, ih]

/-- Each doubling either reaches a fixed point or accounts for a full
    block of strict decreases in the port number. -/
private theorem jump_progress {f : Nat → Nat} (h : ∀ i, f i ≤ i) (k p : Nat) :
    jump k f p ≤ p ∧ (f (jump k f p) = jump k f p ∨ jump k f p + 2^k ≤ p) := by
  induction k generalizing p with
  | zero =>
    rw [jump, Nat.pow_zero]
    refine ⟨h p, ?_⟩
    by_cases he : f p = p
    · exact Or.inl (congrArg f he)
    · exact Or.inr (Nat.lt_of_le_of_ne (h p) he)
  | succ k ih =>
    simp only [jump, Nat.pow_succ]
    obtain ⟨h₁, h₂⟩ := ih p
    obtain ⟨h₃, h₄⟩ := ih (jump k f p)
    refine ⟨Nat.le_trans h₃ h₁, ?_⟩
    rcases h₂ with fixed | drop₁
    · rw [jump_stays fixed k]
      exact .inl fixed
    · rcases h₄ with fixed | drop₂
      · exact .inl fixed
      · exact .inr (by omega)

theorem hop_terminal (a : Raw w n m ρ x gs) (hp : p < 2*n) :
    let q := jump (Encoding.height w n m) (hop gs) p
    q < 2*n ∧ hop gs q = q := by
  obtain ⟨hb, h⟩ := jump_progress (hop_le a.legal) (Encoding.height w n m) p
  refine ⟨Nat.lt_of_le_of_lt hb hp, h.resolve_right ?_⟩
  have := Encoding.height_spec w n m
  omega

#print axioms hop_closed
#print axioms seed_eval
#print axioms seed_depth
#print axioms hop_terminal

end CCV.RowLayout
