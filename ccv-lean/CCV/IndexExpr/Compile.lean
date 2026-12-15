import CCV.IndexExpr.Allocate
import CCV.IndexExpr.Bounds

namespace CCV.IndexExpr.Expr
open Registers Replay

variable {v d n w k : Nat} {x : Bank v} {e : Expr v}

theorem correct (hw : 1 < 2^w) (h : e.Small n x (2^w)) : e.Correct n w x := by
  induction e with
  | lit c =>
    intro d ρ j s _ _
    exact literal_runs j c h
  | param =>
    intro d ρ j s _ _
    exact Writes.load j .param h
  | var i =>
    intro d ρ j s _ p
    change x i < 2^w at h
    rw [code, eval, ← (p i).2]
    exact Writes.load j (.reg (ρ i)) (by rw [Arg.val, (p i).2]; exact h)
  | bin op a b ia ib =>
    intro d ρ j s room p
    rw [extra] at room
    obtain ⟨ha, hb, hx⟩ := h
    have h₁ := bump_val (j := j) (by omega)
    have h₂ := bump_val (j := bump j) (by omega)
    obtain ⟨u, hu, ea, eb, pu⟩ := pair (ia ha) (ib hb) (by omega) p
    obtain ⟨t, ht, et, pt⟩ := op.code_runs (n := n) (w := w) (s := u)
      (j := j) (a := bump j) (b := bump (bump j)) (by omega) (by omega)
      (by rw [ea]; exact ha.lt) (by rw [ea, eb]; exact hx)
    rw [ea, eb] at et
    exact ⟨t, .seq hu ht, et, fun i hi => (pt i hi).trans (pu i hi)⟩
  | log a ia =>
    intro d ρ j s room p
    exact log_writes false (ia h.1) hw h.1.lt room p
  | top a ia =>
    intro d ρ j s room p
    exact log_writes true (ia h.1) hw h.1.lt room p
  | iteLt a b t f ia ib it iF =>
    intro d ρ j s room p
    rw [extra] at room
    obtain ⟨ha, hb, ht, hf⟩ := h
    obtain ⟨u, hu, ea, eb, pu⟩ := pair (ia ha) (ib hb) (by omega) p
    rw [eval]
    split
    · next hlt =>
      obtain ⟨z, hz, ez, pz⟩ := it ht ρ j u (by omega) (p.keep pu)
      have lt : u j < u (bump j) := by rwa [ea, eb]
      exact ⟨z, .seq hu (.yes lt hz), ez, fun i hi => (pz i hi).trans (pu i hi)⟩
    · next hge =>
      obtain ⟨z, hz, ez, pz⟩ := iF hf ρ j u (by omega) (p.keep pu)
      have le : u (bump j) ≤ u j := by rw [ea, eb]; exact Nat.le_of_not_lt hge
      exact ⟨z, .seq hu (.no le hz), ez, fun i hi => (pz i hi).trans (pu i hi)⟩
  | sum a body ia ib =>
    intro d ρ j s room p
    rw [extra] at room
    obtain ⟨ha, hb, ht⟩ := h
    have h₁ := bump_val (j := j) (by omega)
    have h₂ := bump_val (j := bump j) (by omega)
    obtain ⟨u, hu, eu, pu⟩ := ia ha ρ j s (by omega) p
    let f := fun i => body.eval n (push i x)
    have step (r : Bank d) (pr : ∀ i, i < j → r i = u i) (hr : r (bump j) < u j) :=
      ib (hb (r (bump j)) (by rwa [← eu])) (bind (bump j) ρ) (bump (bump j)) r
        (by omega) (((p.keep pu).keep pr).push (by omega) (by omega))
    obtain ⟨t, ht, et, pt⟩ := sumCode_runs (n := n) (s := u) (w := w) f
      (j := j) (a := bump j) (b := bump (bump j)) (by omega) (by omega)
      (by rw [eu]; exact ha.lt) (by rw [eu]; exact ht) step
    rw [eu] at et
    exact ⟨t, .seq hu ht, et, fun i hi => (pt i hi).trans (pu i hi)⟩

theorem one_fits (n : Nat) (hk : 0 < k) : 1 < 2^(k * sizeBits n) :=
  Nat.lt_of_lt_of_le (show 1 < n+2 by omega) (Nat.le_trans
    (Nat.le_self_pow (Nat.ne_of_gt hk) _) (polynomial_fit n k))

theorem fit_degree (n : Nat) {a : Nat} (h : a ≤ k) : (n+2)^a ≤ 2^(k * sizeBits n) :=
  Nat.le_trans (Nat.pow_le_pow_right (by omega) h) (polynomial_fit n k)

/-- The caller bounds only free variables. The exponent covers the dynamic
    indices and partial sums of all nested computations automatically. -/
theorem runs (e : Expr v) (r : Nat) (hk : 0 < k) (he : e.degree r ≤ k)
    (hs : ∀ i, x i < (n+2)^r) (ρ : Fin v → Fin d) (j : Fin d) (s : Bank d)
    (room : j.val + e.extra < d) (p : Placed ρ x s j) :
    Writes n (k * sizeBits n) (e.code ρ j) s j (e.eval n x) :=
  correct (one_fits n hk) (e.small_of_bound r n x hs (fit_degree n he)) ρ j s room p

#print axioms correct
#print axioms runs

end CCV.IndexExpr.Expr
