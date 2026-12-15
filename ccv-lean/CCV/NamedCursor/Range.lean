import CCV.NamedCursor.Table
import CCV.TreeCursor.FoldEq

namespace CCV.NamedCursor.Engine
open IndexExpr TreeCursor
open VM (Tracks)

abbrev Leaves := E → E → E → E → E → Wire

def fo {α : Type} [OfNat α 1] [OfNat α 0] (r a b t n off : α) : Args α :=
  ⟨1,r,a,b,n,off,0,t⟩

def range (r a b t n : E) := jump (fo r a b t n 0)

def foldBody (G : Leaves) (p : Args E) : Wire :=
  let l := p.u/2
  let recAt := fun n i => jump (fo p.kind p.a p.b p.t n i)
  let step := fun op => fork op (recAt l p.v) (recAt (p.u-l) (p.v+l))
  branch p.u 1 (branch p.kind 2 (lit false) (lit true))
    (branch p.u 2 (G p.kind p.a p.b p.t p.v) (branch p.kind 2 (step .or) (step .and)))

namespace Context
variable {C : Context} {G : Leaves} {r a b t n : Nat} {f : Nat → Words.Expr}

structure LeavesAt (C : Context) (G : Leaves) (r a b t n : Nat) (f : Nat → Words.Expr) : Prop where
  small : r < C.vm.cap ∧ a < C.vm.cap ∧ b < C.vm.cap ∧ t < C.vm.cap ∧ n ≤ C.B
  point : ∀ (x : X) (u v w k j : E), u.eval C.vm.z x = r → v.eval C.vm.z x = a →
    w.eval C.vm.z x = b → k.eval C.vm.z x = t → j.eval C.vm.z x < n →
      C.vm.Tracks x (f (j.eval C.vm.z x)) (G u v w k j)

theorem fold_tree (ready : C.vm.Offers 1 (foldBody G fields)) (leaves : C.LeavesAt G r a b t n f)
    (m off : Nat) (h : off+m ≤ n) : C.vm.Calls (fo r a b t m off)
      (Fold.tree (decide (2 ≤ r)) m (fun i => f (off+i))) := by
  have bd := C.bounds
  have sm := leaves.small
  induction m using Nat.strongRecOn generalizing off with
  | ind m ih =>
    apply VM.enter ready rfl (by unfold Args.Small; dsimp only [fo]; omega)
    intro c d j
    unfold foldBody
    rcases show m = 0 ∨ m = 1 ∨ 1 < m by omega with rfl | rfl | hm
    · rw [Fold.tree_zero]
      refine Tracks.left Nat.zero_lt_one ?_
      by_cases h₀ : r < 2
      · rw [decide_eq_false (by omega : ¬ 2 ≤ r)]
        exact Tracks.left h₀ (Tracks.lit false)
      · rw [decide_eq_true (by omega : 2 ≤ r)]
        exact Tracks.right h₀ (Tracks.lit true)
    · rw [Fold.tree_one, Nat.add_zero]
      refine Tracks.right (Nat.lt_irrefl 1) (Tracks.left (Nat.lt_succ_self 1) ?_)
      exact leaves.point _ _ _ _ _ _ rfl rfl rfl rfl h
    · refine Tracks.right (show ¬ m < 1 by omega) (Tracks.right (show ¬ m < 2 by omega) ?_)
      have hl := ih (m/2) (by omega) off (by omega)
      have hr := ih (m-m/2) (by omega) (off+m/2) (by omega)
      rw [Fold.tree_split _ _ hm]
      simp only [← Nat.add_assoc off]
      by_cases h₀ : r < 2
      · simp only [decide_eq_false (by omega : ¬ 2 ≤ r), Bool.false_eq_true, ite_false] at hl hr ⊢
        exact Tracks.left h₀ (Tracks.or (Tracks.jump hl) (Tracks.jump hr))
      · simp only [decide_eq_true (by omega : 2 ≤ r), ite_true] at hl hr ⊢
        exact Tracks.right h₀ (Tracks.and (Tracks.jump hl) (Tracks.jump hr))

theorem fold_at (ready : C.vm.Offers 1 (foldBody G fields)) (leaves : C.LeavesAt G r a b t n f)
    {x : X} {u v w k m : E} (hu : u.eval C.vm.z x = r) (hv : v.eval C.vm.z x = a)
    (hw : w.eval C.vm.z x = b) (hk : k.eval C.vm.z x = t) (hm : m.eval C.vm.z x = n) :
    C.vm.Tracks x (Fold.tree (decide (2 ≤ r)) n f) (range u v w k m) := by
  have h := fold_tree ready leaves n 0 (by omega)
  simp only [Nat.zero_add] at h
  apply Tracks.jump
  simp only [fo, eval, hu, hv, hw, hk, hm]
  exact h

#print axioms fold_at

end Context
end CCV.NamedCursor.Engine
