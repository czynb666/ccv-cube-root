import CCV.BuildCursor.Compose

namespace CCV.BuildCursor
open Sharing IndexExpr

variable {α A : Type} {p : Nat → Build A} {next : Nat → A → Build A} {N : Nat}

/-- A sequential table: unlike `parB`, a round can read earlier rounds.
    `state b j` addresses the result just before round `j`. -/
def scan (n k : E) (init : Plan α) (move : E → α → Plan α) (state : E → E → α) : Plan α :=
  fun b =>
    let seed := init b
    ⟨seed.size + k*n, state b k, fun j r =>
      let pos := j-seed.size
      let t := pos/n
      let round := move t (state b t) (b+(seed.size+t*n))
      dispatch j seed.size (seed.emit j r) (round.emit (pos%n) r)⟩

structure Rounds (p : Nat → Build A) (next : Nat → A → Build A) (N : Nat) : Prop where
  step : ∀ k, p (k+1) = seqB (p k) (next k)
  stride : ∀ k a b, (next k a b).size = N

theorem Rounds.size (h : Rounds p next N) (k b : Nat) :
    (p k b).size = (p 0 b).size + k*N := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.add_zero]
  | succ k ih => rw [h.step]; simp only [seqB, h.stride, ih, Nat.succ_mul, Nat.add_assoc]

theorem Rounds.keep (h : Rounds p next N) {t k j b : Nat} (ht : t ≤ k) (hj : j < (p t b).size) :
    (p k b).gate j = (p t b).gate j := by
  induction k with
  | zero => rw [Nat.eq_zero_of_le_zero ht]
  | succ k ih =>
    by_cases he : t = k+1
    · rw [he]
    have le : t ≤ k := by omega
    have hl : j < (p k b).size := by
      rw [h.size] at hj ⊢
      exact Nat.lt_of_lt_of_le hj (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)
    rw [h.step]
    exact (ite_eq_left hl).trans (ih le)

theorem Rounds.round (h : Rounds p next N) {t k j b : Nat} (ht : t < k) (hj : j < N) :
    (p k b).gate ((p t b).size+j) = (next t (p t b).out (b+(p t b).size)).gate j := by
  have len : (p t b).size+j < (p (t+1) b).size := by
    rw [h.step]; exact Nat.add_lt_add_left (by rw [h.stride]; exact hj) _
  rw [h.keep ht len, h.step]
  simp only [seqB, ite_eq_right (show ¬ (p t b).size+j < (p t b).size by omega),
    Nat.add_sub_cancel_left]

theorem scan_models {z i : Nat} {R : α → A → Prop} {n k : E} {init : Plan α}
    {move : E → α → Plan α} {state : E → E → α}
    (h : Rounds p next (val z i n)) (seed : Models z i R init (p 0))
    (layout : ∀ b t, val z i t ≤ val z i k → R (state b t) (p (val z i t) (val z i b)).out)
    (run : ∀ t a x, val z i t < val z i k → R a x → Models z i R (move t a) (next (val z i t) x)) :
    Models z i R (scan n k init move state) (p (val z i k)) := by
  intro b
  have span (t : E) : val z i ((init b).size+t*n) = (p (val z i t) (val z i b)).size := by
    rw [h.size]
    exact congrArg (· + val z i t * val z i n) (seed b).size
  refine ⟨span k, layout b k (Nat.le_refl _), ?_⟩
  intro j r hi hj
  apply dispatch_spec
  · intro hl
    rw [(seed b).size] at hl
    rw [h.keep (Nat.zero_le _) hl]
    exact (seed b).gate j r hi hl
  · intro hr
    let pos := j-(init b).size
    let t := pos/n
    have eq : val z i pos = val z i j - val z i (init b).size := rfl
    rw [h.size, ← (seed b).size] at hj
    have hpos : val z i pos < val z i k * val z i n := by omega
    obtain ⟨ht, hm, he, _⟩ := parB_decode (k := val z i k) (n := val z i n)
      (val z i (init b).size) (fun _ => pureB ()) hpos
    change val z i t < val z i k at ht
    change val z i (pos%n) < val z i n at hm
    have code := run t _ _ ht (layout b t (Nat.le_of_lt ht))
    let off := (init b).size+t*n
    have addr : val z i j = (p (val z i t) (val z i b)).size + val z i (pos%n) := by
      rw [h.size, ← (seed b).size]
      exact (show val z i j = val z i (init b).size + val z i pos by omega).trans he
    have base : val z i (b+off) = val z i b + (p (val z i t) (val z i b)).size :=
      congrArg (val z i b + ·) (span t)
    rw [addr, h.round ht hm, ← base]
    exact (code _).gate (pos%n) r hi (by rw [h.stride]; exact hm)

#print axioms Rounds.round
#print axioms scan_models

end CCV.BuildCursor
