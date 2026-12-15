import CCV.IndexExpr.Arithmetic
import CCV.IndexExpr.Log
import CCV.IndexExpr.Sum

namespace CCV.IndexExpr
open Registers

variable {d v n w : Nat} {j : Fin d} {s t : Bank d} {x : Bank v} {ρ : Fin v → Fin d}

/-- `code` is total; `extra` proves that the fallback at the end of a
    register bank is unreachable for each recursive call. -/
def bump (j : Fin d) : Fin d := if h : j.val + 1 < d then ⟨j.val + 1, h⟩ else j

theorem bump_val (h : j.val + 1 < d) : (bump j).val = j.val + 1 := by simp [bump, h]

def bind (a : Fin d) (ρ : Fin v → Fin d) : Fin (v+1) → Fin d := Fin.cases a ρ

/-- Source variables live strictly below the writable suffix. -/
def Placed (ρ : Fin v → Fin d) (x : Bank v) (s : Bank d) (j : Fin d) : Prop :=
  ∀ i, ρ i < j ∧ s (ρ i) = x i

theorem Placed.keep (p : Placed ρ x s j) (h : ∀ i, i < j → t i = s i) : Placed ρ x t j :=
  fun i => ⟨(p i).1, (h _ (p i).1).trans (p i).2⟩

theorem Placed.lift {a : Fin d} (p : Placed ρ x s j) (h : j < a) : Placed ρ x s a :=
  fun i => ⟨Fin.lt_trans (p i).1 h, (p i).2⟩

theorem Placed.push {a b : Fin d} (p : Placed ρ x s j) (h : j < a) (h' : a < b) :
    Placed (bind a ρ) (IndexExpr.push (s a) x) s b := by
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨h', rfl⟩
  | succ i => exact ((p.lift h).lift h') i

namespace Expr

/-- Number of registers above the destination. Test storage can be reused by
    either conditional arm, and body storage is reused on every iteration. -/
def extra {v : Nat} : Expr v → Nat
  | .lit _ | .param | .var _ => 0
  | .bin _ a b => max 2 (max a.extra (1 + b.extra))
  | .log a | .top a => max 3 a.extra
  | .iteLt a b t f => max (max a.extra (1 + b.extra)) (max t.extra f.extra)
  | .sum a body => max a.extra (2 + body.extra)

def code {v : Nat} (ρ : Fin v → Fin d) (j : Fin d) : Expr v → Stmt d
  | .lit c => literal j c
  | .param => .set j .param
  | .var i => .set j (.reg (ρ i))
  | .bin op a b => .seq (.seq (a.code ρ j) (b.code ρ (bump j)))
      (op.code j (bump j) (bump (bump j)))
  | .log a => .seq (a.code ρ j) (logCode false j (bump j) (bump (bump j)) (bump (bump (bump j))))
  | .top a => .seq (a.code ρ j) (logCode true j (bump j) (bump (bump j)) (bump (bump (bump j))))
  | .iteLt a b t f => .seq (.seq (a.code ρ j) (b.code ρ (bump j)))
      (.branch (.reg j) (.reg (bump j)) (t.code ρ j) (f.code ρ j))
  | .sum a body => .seq (a.code ρ j)
      (sumCode j (bump j) (bump (bump j)) (body.code (bind (bump j) ρ) (bump (bump j))))

/-- Specification at a fixed word size and source environment. No condition
    on the new suffix is needed even when a branch or loop reuses it. -/
def Correct (n w : Nat) (x : Bank v) (e : Expr v) : Prop :=
  ∀ {d} (ρ : Fin v → Fin d) (j : Fin d) (s : Bank d), j.val + e.extra < d →
    Placed ρ x s j → Writes n w (e.code ρ j) s j (e.eval n x)

theorem pair {a b : Expr v} (ha : a.Correct n w x) (hb : b.Correct n w x)
    (room : j.val + max a.extra (1 + b.extra) < d) (p : Placed ρ x s j) :
    ∃ t, Runs n w (.seq (a.code ρ j) (b.code ρ (bump j))) s t ∧
      t j = a.eval n x ∧ t (bump j) = b.eval n x ∧ ∀ i, i < j → t i = s i := by
  have h := bump_val (j := j) (by omega)
  have lt : j < bump j := by omega
  obtain ⟨u, hu, eu, pu⟩ := ha ρ j s (by omega) p
  obtain ⟨t, ht, et, pt⟩ := hb ρ (bump j) u (by omega) ((p.keep pu).lift lt)
  exact ⟨t, .seq hu ht, (pt j lt).trans eu, et,
    fun i hi => (pt i (Fin.lt_trans hi lt)).trans (pu i hi)⟩

theorem log_writes {a : Expr v} (top : Bool) (ha : a.Correct n w x)
    (hw : 1 < 2^w) (hx : a.eval n x < 2^w) (room : j.val + max 3 a.extra < d)
    (p : Placed ρ x s j) :
    Writes n w (.seq (a.code ρ j) (logCode top j (bump j) (bump (bump j)) (bump (bump (bump j)))))
      s j (if top then 2 ^ (a.eval n x).log2 else (a.eval n x).log2) := by
  have h₁ := bump_val (j := j) (by omega)
  have h₂ := bump_val (j := bump j) (by omega)
  have h₃ := bump_val (j := bump (bump j)) (by omega)
  obtain ⟨u, hu, eu, pu⟩ := ha ρ j s (by omega) p
  obtain ⟨t, ht, et, pt⟩ := logCode_runs (n := n) (s := u) (w := w) top
    (j := j) (a := bump j) (b := bump (bump j)) (c := bump (bump (bump j)))
    (by omega) (by omega) (by omega) hw (by rwa [eu])
  rw [eu] at et
  exact ⟨t, .seq hu ht, et, fun i hi => (pt i hi).trans (pu i hi)⟩

end Expr
end CCV.IndexExpr
