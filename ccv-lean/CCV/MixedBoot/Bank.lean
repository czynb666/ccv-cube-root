import CCV.MixedBoot.Lane
import CCV.MixedBoot.Values

namespace CCV.MixedBoot

open Sharing Words MixedSchedule
open MixedSchedule.Route (TapeWires)
open Encoding.Extra.Mixed (Data)
open MixedInput (inputs ok)

variable {m P a z d : Nat} (hn : 3 ≤ a+1) {b : Data m P (a+1)}
    {v : Trace} {ρ : Env} {src : Bus}

def evalTape (m P : Nat) (ρ : Env) : Tape P (a+1) :=
  if P = 0 then fun _ => false else fun k =>
    let r := MixedSchedule.splitAt (u := coords P (a+1)) (v := width P (a+1)) k
    let q := part P a r.1
    (formula hn m q.1 q.2 r.2).eval ρ

theorem array_spec (hx : Rep v ρ z d (inputs m P (a+1)) src Expr.var) :
    Spec v z (arrayB hn m P src) (coords P (a+1) * stride m P (a+1)) fun r =>
      ∀ k, k < coords P (a+1) →
        Rep v ρ (z+coords P (a+1)*stride m P (a+1))
          (d+laneD (width P (a+1)) (Boot.fieldDepth m P (a+1))) (2*width P (a+1)+1)
          (r k) (formula hn m (part P a k).1 (part P a k).2) := by
  apply parWords_spec (f := fun k => formula hn m (part P a k).1 (part P a k).2)
  exact fun k _ => coord_spec hn (hx.mono (Nat.le_add_right _ _) (Nat.le_refl _)) k

theorem rewire {α β : Type} {p : Build α} {n : Nat} {Q : α → Prop} {R : β → Prop}
    (f : α → β) (h : Spec v z p n Q) (g : ∀ t, Q t → R (f t)) :
    Spec v z (seqB p fun t => pureB (f t)) n R :=
  Spec.seq (m := 0) h (fun t ht => Spec.pure (g t ht))

/-- All coordinates can be read at the end of the parallel block. The bit
    projection drops high wires by alias, without a conversion circuit. -/
theorem raw_spec (hx : Rep v ρ z d (inputs m P (a+1)) src Expr.var) :
    Spec v z (bankB hn m P src) (cost m P (a+1))
      (TapeWires v ρ (z+cost m P (a+1)) (d+delay m P (a+1)) (evalTape hn m P ρ)) := by
  rw [bankB, cost, delay, evalTape]
  split
  · refine rewire (fun t _ => t) (treeLitB_spec (ρ := ρ) false) ?_
    intro t ht
    exact fun _ => ht.mono (Nat.le_refl _) (Nat.zero_le _)
  · refine rewire (fun r k => r (k / width P (a+1)) (k % width P (a+1)))
      (array_spec hn (m := m) (P := P) hx) ?_
    intro r hr k
    let q := MixedSchedule.splitAt (u := coords P (a+1)) (v := width P (a+1)) k
    have h := hr q.1 q.1.isLt q.2 (by have := q.2.isLt; omega)
    exact ⟨h.lt, h.eval, h.depth⟩

theorem evalTape_eq (ha : ok b = true) :
    evalTape hn m P b.env = send (Boot.bank hn b) := by
  by_cases hp : P = 0
  · subst P
    funext k
    simp [evalTape, Boot.empty, send]
  funext k
  let r := MixedSchedule.splitAt (u := coords P (a+1)) (v := width P (a+1)) k
  rw [evalTape, ite_eq_right hp]
  change (formula hn m (part P a r.1).1 (part P a r.1).2 r.2).eval _ = _
  rw [part, dite_eq_left r.1.isLt, formula_eq hn ha _ _ r.2.isLt, Boot.expr_eq hn ha _ _ r.2.isLt]
  rfl

theorem bank_spec (ha : ok b = true) (hx : Rep v b.env z d (inputs m P (a+1)) src Expr.var) :
    Spec v z (bankB hn m P src) (cost m P (a+1))
      (TapeWires v b.env (z+cost m P (a+1)) (d+delay m P (a+1)) (send (Boot.bank hn b))) := by
  rw [← evalTape_eq hn ha]
  exact raw_spec hn hx

theorem padding (ha : ok b = true) {i : Fin (pad P)} (hi : Boot.base b P ≤ i.val)
    (c : Fin (a+1)) (j : Fin (width P (a+1))) :
    evalTape hn m P b.env (pin i c j) = false := by
  rw [evalTape_eq hn ha, send_pin, Boot.padding hn ha hi]
  simp

#print axioms array_spec
#print axioms raw_spec
#print axioms evalTape_eq
#print axioms bank_spec
#print axioms padding

end CCV.MixedBoot
