import CCV.Sharing.Address

namespace CCV.Sharing.Cursor
open Words Replay

inductive View (α : Type) where
  | leaf (g : Gate)
  | fork (op : Op) (l r : α)

variable {α β : Type}

def View.map (f : α → β) : View α → View β
  | .leaf g => .leaf g
  | .fork op l r => .fork op (f l) (f r)

def View.Both (P : α → Prop) : View α → Prop
  | .leaf _ => True
  | .fork _ l r => P l ∧ P r

def view (src : Bus) : Expr → View Expr
  | .lit c => .leaf (.lit c)
  | .var i => .leaf (.bin .and (src i) (src i))
  | .and l r => .fork .and l r
  | .or l r => .fork .or l r
  | .xor l r => .fork .xor l r
  | .not l => .fork .nand l l

/-- One live descriptor, remaining height, base, and relative index. The other
    subtree is never requested. No `Expr` or evaluation tape is an argument. -/
def walk (next : α → View α) : Nat → α → Nat → Nat → Gate
  | 0, u, _, i => match next u with
    | .leaf g => padGate 0 g i
    | .fork .. => .lit false
  | h+1, u, b, i => match next u with
    | .leaf g => padGate (h+1) g i
    | .fork op l r =>
      if i < slots h then walk next h l b i else
      if i < slots h + slots h then walk next h r (b + slots h) (i-slots h) else
      .bin op (root b h) (root (b+slots h) h)

theorem walk_slot (src : Bus) (h : Nat) (e : Expr) (b i : Nat) :
    walk (view src) h e b i = slot src h e b i := by
  induction h generalizing e b i with
  | zero => cases e <;> rfl
  | succ h ih => cases e <;> simp only [walk, view, slot, nodeGate, ih]

theorem walk_correct {src : Bus} (next : α → View α) (denote : α → Expr)
    (sim : ∀ u, view src (denote u) = (next u).map denote) (h : Nat) (u : α) (b i : Nat) :
    walk next h u b i = slot src h (denote u) b i := by
  rw [← walk_slot]
  induction h generalizing u b i with
  | zero => rw [walk, walk, sim]; cases next u <;> rfl
  | succ h ih => rw [walk, walk, sim]; cases next u <;> simp only [View.map, ih]

/-- An inductive invariant on actual query transitions, not a space theorem
    about the Lean runtime or a finite-tape implementation. -/
inductive Visits (next : α → View α) : Nat → α → Nat → Nat → Nat → α → Nat → Nat → Prop
  | here {h u b i} : Visits next h u b i h u b i
  | left {h u b i op l r k a c j} (he : next u = .fork op l r) (hi : i < slots h)
      (hv : Visits next h l b i k a c j) : Visits next (h+1) u b i k a c j
  | right {h u b i op l r k a c j} (he : next u = .fork op l r) (hl : slots h ≤ i)
      (hi : i < slots h + slots h) (hv : Visits next h r (b+slots h) (i-slots h) k a c j) :
      Visits next (h+1) u b i k a c j

theorem Visits.bounds {next : α → View α} {h u b i k a c j}
    (hv : Visits next h u b i k a c j) (hi : i < slots h) (P : α → Prop)
    (start : P u) (pres : ∀ x, P x → (next x).Both P) :
    k ≤ h ∧ P a ∧ b ≤ c ∧ c+slots k ≤ b+slots h ∧ j < slots k ∧ c+j = b+i := by
  induction hv with
  | here => exact ⟨Nat.le_refl _,start,Nat.le_refl _,Nat.le_refl _,hi,rfl⟩
  | @left h u b i op l r k a c j he hl _ ih =>
    have t := pres u start
    rw [he, View.Both] at t
    obtain ⟨a1,a2,a3,a4,a5,a6⟩ := ih hl t.1
    rw [slots_step]
    exact ⟨by omega,a2,a3,by omega,a5,a6⟩
  | @right h u b i op l r k a c j he hl hr _ ih =>
    have t := pres u start
    rw [he, View.Both] at t
    obtain ⟨a1,a2,a3,a4,a5,a6⟩ := ih (by omega) t.2
    rw [slots_step]
    exact ⟨by omega,a2,by omega,by omega,a5,by omega⟩

#print axioms walk_correct
#print axioms Visits.bounds

end CCV.Sharing.Cursor
