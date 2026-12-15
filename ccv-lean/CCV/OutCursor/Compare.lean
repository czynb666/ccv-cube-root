import CCV.BuildCursor.LeafTemplate
import CCV.MixedOut.Checks
import CCV.OutCursor.Emit
import CCV.OutCursor.Signed
import CCV.OutCursor.Terms

namespace CCV.OutCursor
open BuildCursor StageCursor Layout
open MixedOut (cmpB cmpN emit emit_size)
open MixedOut.Checks (Comparison bothB)
open Sharing (Bus patch seqB sleB sleN root)

variable {z i : Nat} {f : Cols} {F : Nat → Bus}

def comparison (a : Alu) (P n : E) (f : Cols) (x : ExprT 7 × ExprT 7) : Plan E :=
  chain (compile a P n f x.1) fun l =>
  chain (compile a P n f x.2) (sle (cap P n) (work P n 7) l)

theorem comparison_models (a : Alu) (P n : E) (hf : ColsOK z i f F)
    {x : ExprT 7 × ExprT 7} {X : Comparison (val z i n)} (hx : PairOK z i x X) :
    Models z i (PinOK z i) (comparison a P n f x)
      (cmpB emit (val z i P) (fun j => F j.val) X.left X.right) := by
  refine (compile_models a P n hf hx.1).chain fun _ _ hl => ?_
  refine (compile_models a P n hf hx.2).chain fun _ _ hr => ?_
  have h := sle_models (work P n 7) (cap_eq z i P n) hl hr
  rw [work_eq] at h
  exact h

/-- The final slot is the signed comparator's root, independently of the
    two operands. This lets a whole comparison bank return one wire. -/
theorem comparison_layout {n : Nat} (P : Nat) (addr : MixedSchedule.Readout.Address n)
    (X : Comparison n) (b : Nat) :
    let c := cmpB emit P addr X.left X.right b
    c.size = cmpN P n ∧ c.out = b + (cmpN P n - 1) := by
  constructor
  · simp only [cmpB, seqB, emit_size, sleB, patch, cmpN, sleN]
  · simp only [cmpB, seqB, emit_size, sleB, patch, root, cmpN, sleN]
    have h := Sharing.slots_pos (2*MixedSchedule.Readout.height P n+5)
    omega

private def andPin (s t : E) : Plan E :=
  straight 3 (fun b => b+2) (Leaf.node 0 .and (Leaf.pin 0 s) (Leaf.pin 0 t))

private theorem andPin_models {s t : E} {S T : Nat} (hs : PinOK z i s S) (ht : PinOK z i t T) :
    Models z i (PinOK z i) (andPin s t) (patch 1 (.and (.var S) (.var T)) id) := by
  refine straight_models (fun _ => rfl) (fun _ => rfl) ?_
  exact Leaf.render_node 0 .and
    (Leaf.render_pin 0 (src := id) (i := S) hs) (Leaf.render_pin 0 (src := id) (i := T) ht)

def both (a : Alu) (P k : E) (f : Cols) : Plan E :=
  chain (comparison a P (k+1) f (first k)) fun s =>
  chain (comparison a P (k+1) f (second k)) (andPin s)

theorem both_models (a : Alu) (P k : E) (hf : ColsOK z i f F) :
    Models z i (PinOK z i) (both a P k f)
      (bothB emit (val z i P) (fun j => F j.val)
        (MixedOut.Checks.first (val z i k)) (MixedOut.Checks.second (val z i k))) :=
  (comparison_models a P (k+1) hf (first_ok k)).chain fun _ _ hs =>
  (comparison_models a P (k+1) hf (second_ok k)).chain fun _ _ ht => andPin_models hs ht

#print axioms comparison_models
#print axioms comparison_layout
#print axioms both_models
end CCV.OutCursor
