import CCV.IndexExpr.Compile

namespace CCV.IndexExpr
open Registers Replay

/-- A gate descriptor is computed only from indices. A branch can change
    both the kind of the gate and its addresses. -/
inductive GateExpr (v : Nat) where
  | lit (c : Bool)
  | inp (a : Expr v)
  | bin (op : Op) (a b : Expr v)
  | branch (a b : Expr v) (t f : GateExpr v)

namespace GateExpr
variable {d v k r n : Nat} {x : Bank v} {ρ : Fin v → Fin d} {j : Fin d} {s : Bank d}

def eval (n : Nat) (x : Bank v) : GateExpr v → Gate
  | .lit c => .lit c
  | .inp e => .inp (e.eval n x)
  | .bin op a b => .bin op (a.eval n x) (b.eval n x)
  | .branch a b t f => if a.eval n x < b.eval n x then t.eval n x else f.eval n x

def degree (r : Nat) : GateExpr v → Nat
  | .lit _ => 0
  | .inp e => e.degree r
  | .bin _ a b => max (a.degree r) (b.degree r)
  | .branch a b t f => max (max (a.degree r) (b.degree r)) (max (t.degree r) (f.degree r))

def extra : GateExpr v → Nat
  | .lit _ => 0
  | .inp e => e.extra
  | .bin _ a b => max a.extra (1 + b.extra)
  | .branch a b t f => max (max a.extra (1 + b.extra)) (max t.extra f.extra)

def code (ρ : Fin v → Fin d) (j : Fin d) : GateExpr v → Query d
  | .lit c => .lit c
  | .inp e => .pre (e.code ρ j) (.inp j)
  | .bin op a b => .pre (.seq (a.code ρ j) (b.code ρ (bump j))) (.bin op j (bump j))
  | .branch a b t f => .pre (.seq (a.code ρ j) (b.code ρ (bump j)))
      (.branch (.reg j) (.reg (bump j)) (t.code ρ j) (f.code ρ j))

theorem yields (g : GateExpr v) (r : Nat) (hk : 0 < k) (hg : g.degree r ≤ k)
    (hx : ∀ i, x i < (n+2)^r) (room : j.val + g.extra < d) (p : Placed ρ x s j) :
    Yields n (k * sizeBits n) (g.code ρ j) s (g.eval n x) := by
  have ok (a : Expr v) (h : a.degree r ≤ k) : a.Correct n (k * sizeBits n) x :=
    a.runs r hk h hx
  induction g generalizing s with
  | lit => exact .lit
  | inp e =>
    obtain ⟨t, ht, et, _⟩ := ok e hg ρ j s room p
    rw [eval, ← et]
    exact .pre ht .inp
  | bin op a b =>
    rw [degree] at hg
    obtain ⟨t, ht, ea, eb, _⟩ := Expr.pair (ok a (by omega)) (ok b (by omega)) room p
    rw [eval, ← ea, ← eb]
    exact .pre ht .bin
  | branch a b t f it iF =>
    rw [degree] at hg
    rw [extra] at room
    obtain ⟨u, hu, ea, eb, pu⟩ := Expr.pair (ok a (by omega)) (ok b (by omega)) (by omega) p
    rw [eval]
    split
    · have lt : u j < u (bump j) := by rwa [ea, eb]
      exact .pre hu (.yes lt (it (by omega) (by omega) (p.keep pu)))
    · next hn =>
      have le : u (bump j) ≤ u j := by rw [ea, eb]; exact Nat.le_of_not_lt hn
      exact .pre hu (.no le (iF (by omega) (by omega) (p.keep pu)))

#print axioms yields

end GateExpr
end CCV.IndexExpr
