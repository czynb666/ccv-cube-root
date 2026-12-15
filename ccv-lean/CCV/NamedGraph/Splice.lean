import CCV.Sharing.BackendDag

namespace CCV.NamedGraph
open Replay Sharing

def shift (base : Nat) (pins : Nat → Nat) : Gate → Gate
  | .lit b => .lit b
  | .inp j => .bin .or (pins j) (pins j)
  | .bin op l r => .bin op (base+l) (base+r)

/-- Reserve one lane per gate of the second graph, including its input gates. -/
def splice (a b : Dag) (pins : Nat → Nat) : Dag :=
  extend a (⟨b.size, fun i => shift a.size pins (b.gate i), ()⟩ : Pack Unit)

variable {a b : Dag} {pins : Nat → Nat} {i k : Nat}

theorem splice_size (a b : Dag) (pins : Nat → Nat) :
    (splice a b pins).size = a.size + b.size := rfl

theorem old_eval (b : Dag) (pins : Nat → Nat) (xs : List Bool) (hi : i < a.size) :
    (splice a b pins).eval xs i = a.eval xs i := extend_eval_old _ _ _ hi

theorem old_depth (b : Dag) (pins : Nat → Nat) (hi : i < a.size) :
    (splice a b pins).depth i = a.depth i := extend_depth_old _ _ hi

theorem splice_gate (h : ∀ j, j < b.inputs → pins j < a.size) (hi : i < b.size) :
    (splice a b pins).gate (a.size+i) = shift a.size pins (b.gate i) := by
  unfold splice
  rw [extend_gate_new _ _ hi]
  apply repairGate_fixed.mpr
  change Legal (a.size+i) (shift a.size pins (b.gate i))
  cases e : b.gate i with
  | lit => trivial
  | inp j =>
    have hw := h j (b.inp_lt hi e)
    change pins j < a.size + i ∧ pins j < a.size + i
    omega
  | bin op l r =>
    have hw := b.bin_lt hi e
    change a.size+l < a.size+i ∧ a.size+r < a.size+i
    omega

theorem splice_spec (xs ys : List Bool)
    (h : ∀ j, j < b.inputs → pins j < a.size ∧ a.depth (pins j) ≤ k ∧
      a.eval xs (pins j) = ys[j]?.getD false) (hi : i < b.size) :
    (splice a b pins).depth (a.size+i) ≤ k+1+b.depth i ∧
    (splice a b pins).eval xs (a.size+i) = b.eval ys i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hw : a.size+i < (splice a b pins).size := Nat.add_lt_add_left hi _
    have hg := splice_gate (fun j hj => (h j hj).1) hi
    rw [Dag.depth_eq _ hw, Dag.eval_eq _ xs hw, hg, b.depth_eq hi, b.eval_eq ys hi]
    cases e : b.gate i with
    | lit => exact ⟨Nat.zero_le _,rfl⟩
    | inp j =>
      obtain ⟨hj,hd,hv⟩ := h j (b.inp_lt hi e)
      simp only [shift, Gate.fold, old_depth _ _ hj, old_eval _ _ _ hj, hv, Op.eval,
        Bool.or_self, Nat.max_self, Nat.add_zero, and_true]
      exact Nat.succ_le_succ hd
    | bin op l r =>
      have hp := b.bin_lt hi e
      obtain ⟨dl,vl⟩ := ih l hp.1 (Nat.lt_trans hp.1 hi)
      obtain ⟨dr,vr⟩ := ih r hp.2 (Nat.lt_trans hp.2 hi)
      simp only [shift, Gate.fold, vl, vr, and_true]
      omega

#print axioms splice_gate
#print axioms splice_spec

end CCV.NamedGraph
