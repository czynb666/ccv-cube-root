import CCV.TreeCursor.Lower
import CCV.Sharing.Cursor

namespace CCV.TreeCursor.Walker
open Replay Registers Sharing

variable {v : Nat} {α : Type}

/-- A local simulation for arbitrary cursor descriptors, with no requirement
    that all nodes use the same opcode or even the same descriptor tag.
    `P` can restrict all obligations to reachable frames. -/
def Local (a : Loop v) (r n : Nat) (next : α → Cursor.View α)
    (enc : Nat → α → Nat → Nat → Bank v) (P : Nat → α → Nat → Nat → Prop) : Prop :=
  ∀ h u b j, P h u b j →
    let x := enc h u b j
    let finish := fun g => a.test.eval n x = 0 ∧ a.emit.eval n x = g
    let move := fun k y c i => 0 < a.test.eval n x ∧ a.advance n x = enc k y c i ∧ P k y c i
    (∀ i, x i < (n+2)^r) ∧
    match next u with
    | .leaf g => finish (padGate h g j)
    | .fork op l right => match h with
      | 0 => finish (.lit false)
      | k+1 =>
        if j < slots k then move k l b j else
        if j < slots k + slots k then move k right (b + slots k) (j - slots k) else
        finish (.bin op (root b k) (root (b + slots k) k))

variable {a : Loop v} {r n i h b j : Nat} {u : α} {next : α → Cursor.View α}
  {enc : Nat → α → Nat → Nat → Bank v} {P : Nat → α → Nat → Nat → Prop} {g : Gate}

theorem Local.correct (ok : Local a r n next enc P) (init : P h u b j) :
    a.Returns r n (Cursor.walk next h u b j) (enc h u b j) := by
  induction h generalizing u b j with
  | zero =>
    obtain ⟨bound, law⟩ := ok 0 u b j init
    cases e : next u <;> simp only [Cursor.walk, e] at law ⊢ <;> exact .done bound law.1 law.2
  | succ k ih =>
    obtain ⟨bound, law⟩ := ok (k+1) u b j init
    cases e : next u with
    | leaf g =>
      simp only [e] at law
      rw [Cursor.walk, e]
      exact .done bound law.1 law.2
    | fork op l right =>
      simp only [Cursor.walk, e] at law ⊢
      by_cases left : j < slots k
      · rw [ite_eq_left left] at law ⊢
        exact .more bound law.1 (law.2.1.symm ▸ ih law.2.2)
      rw [ite_eq_right left] at law ⊢
      by_cases lt : j < slots k + slots k
      · rw [ite_eq_left lt] at law ⊢
        exact .more bound law.1 (law.2.1.symm ▸ ih law.2.2)
      rw [ite_eq_right lt] at law ⊢
      exact .done bound law.1 law.2

theorem Local.slot (ok : Local a r n next enc P) (init : P h u b j)
    {src : Bus} (denote : α → Words.Expr)
    (sim : ∀ y, Cursor.view src (denote y) = (next y).map denote)
    (load : a.initial n i = enc h u b j) (hi : i < (n+2)^r) :
    Yields n (a.degree r * sizeBits n) a.query (start a.src i)
      (Sharing.slot src h (denote u) b j) := by
  rw [← Cursor.walk_correct next denote sim]
  refine Loop.at_id (Nat.le_refl _) hi ?_
  rw [load]
  exact ok.correct init

/-- Descriptors and their proof-side simulation may vary with the ID. `a`
    and `r` are fixed across all IDs and all sizes. -/
def Describes (a : Loop v) (r n i : Nat) (g : Gate) : Prop :=
  ∃ (α : Type) (next : α → Cursor.View α), ∃ enc P h u b j,
    Local a r n next enc P ∧ P h u b j ∧ a.initial n i = enc h u b j ∧
      Cursor.walk next h u b j = g

theorem uniform {family : Nat → Dag} (a : Loop v) (r : Nat)
    (size : ∀ n, (family n).size ≤ (n+2)^r) (inputs : ∀ n, (family n).inputs ≤ (n+2)^r)
    (model : ∀ n i, i < (family n).size → Describes a r n i ((family n).gate i)) :
    LogUniform a.gen family (a.degree r) (a.regs*a.degree r+1) := by
  have le (n : Nat) : (n+2)^r ≤ (n+2)^a.degree r :=
    Nat.pow_le_pow_right (by omega) (by unfold Loop.degree; omega)
  apply Query.uniform (a := a.query) (j := a.src) (by unfold Loop.degree; omega)
    (fun n => Nat.le_trans (size n) (le n)) (fun n => Nat.le_trans (inputs n) (le n))
  intro n i hi
  obtain ⟨_, _, _, _, _, _, _, _, ok, init, load, eq⟩ := model n i hi
  refine Loop.at_id (Nat.le_refl _) (Nat.lt_of_lt_of_le hi (size n)) ?_
  rw [load, ← eq]
  exact ok.correct init

#print axioms Local.correct
#print axioms Local.slot
#print axioms uniform

end CCV.TreeCursor.Walker
