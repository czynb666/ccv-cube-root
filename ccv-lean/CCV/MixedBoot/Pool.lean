import CCV.MixedBoot.Select

namespace CCV.MixedBoot.Total

open Sharing Words MixedSchedule
open MixedInput (inputs)
open Encoding.Extra.Mixed (Data)

variable {n m P a z d : Nat} {v : Trace} {src : Bus} {ρ : Env} {α : Type}

def batch (w : Nat) (empty : α) (p : Fin n → Build α) : Build (Nat → α) :=
  parB n w fun k => if hk : k < n then p ⟨k,hk⟩ else pureB empty

theorem batch_spec {w : Nat} {p : Fin n → Build α} (empty : α) (Q : Fin n → α → Prop)
    (h : ∀ k : Fin n, Spec v (z+k.val*w) (p k) w (Q k)) :
    Spec v z (batch w empty p) (n*w) fun out => ∀ k : Fin n, Q k (out k.val) := by
  unfold batch
  refine (Spec.par (p := fun k => if hk : k < n then p ⟨k,hk⟩ else pureB empty)
    (fun k u => ∀ hk : k < n, Q ⟨k,hk⟩ u) ?_).map ?_
  · intro k hk
    rw [dite_eq_left hk]
    exact (h ⟨k,hk⟩).map fun _ hu _ => hu
  · exact fun _ h' k => h' k k.isLt k.isLt

theorem batch_end {k : Fin n} (w z : Nat) : z+k.val*w+w ≤ z+n*w := by
  rw [Nat.add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ k.isLt) _

variable (hn : 3 ≤ a+1)

def poolN (m P N : Nat) := P*17*N * stride m P N
def poolD (m P N : Nat) := laneD (width P N) (Boot.fieldDepth m P N)

def blockB (m : Nat) (src : Bus) (k : Fin (P*17*(a+1))) : Build Bus :=
  let q := MixedSchedule.splitAt (u := P*17) (v := a+1) k
  let r := MixedSchedule.splitAt (u := P) (v := 17) q.1
  candidateB hn m src r.1 r.2 q.2

def poolB (m P : Nat) (src : Bus) : Build (Nat → Bus) :=
  batch (stride m P (a+1)) id (blockB hn (P := P) m src)

def Pool (m P : Nat) (v : Trace) (ρ : Env) (z d : Nat) (out : Nat → Bus) : Prop :=
  ∀ (k : Fin (P*17)) (c : Fin (a+1)),
    let r := MixedSchedule.splitAt (u := P) (v := 17) k
    Rep v ρ z d (2*width P (a+1)+1) (out (pair k c)) (candidate hn m r.1 r.2 c)

theorem pool_spec (hx : Rep v ρ z d (inputs m P (a+1)) src Expr.var) :
    Spec v z (poolB hn m P src) (poolN m P (a+1))
      (Pool hn m P v ρ (z+poolN m P (a+1)) (d+poolD m P (a+1))) := by
  let Q (k : Fin (P*17*(a+1))) (u : Bus) :=
    let q := MixedSchedule.splitAt (u := P*17) (v := a+1) k
    let r := MixedSchedule.splitAt (u := P) (v := 17) q.1
    Rep v ρ (z+poolN m P (a+1)) (d+poolD m P (a+1)) (2*width P (a+1)+1)
      u (candidate hn m r.1 r.2 q.2)
  refine (batch_spec (p := blockB hn m src) (w := stride m P (a+1)) id Q ?_).map ?_
  · intro k
    let q := MixedSchedule.splitAt (u := P*17) (v := a+1) k
    let r := MixedSchedule.splitAt (u := P) (v := 17) q.1
    have hr := hx.mono (Nat.le_add_right z (k.val*stride m P (a+1))) (Nat.le_refl d)
    apply (candidate_spec hn hr r.1 r.2 q.2).map
    exact fun _ h => h.mono (batch_end (k := k) _ _) (Nat.le_refl _)
  · intro out h k c
    have hc := h (pair k c)
    simp only [Q, split_pair] at hc
    exact hc

/-- The raw-input prefix and one physical bit of every candidate share a
    single, statically indexed bus for the balanced selector. -/
def wires (m P N : Nat) (src : Bus) (out : Nat → Bus) (c t : Nat) : Bus :=
  merge (inputs m P N) src fun k => out (k*N+c) t

variable {out : Nat → Bus} {b : Data m P (a+1)}

theorem wires_rep (hx : Rep v b.env z d (inputs m P (a+1)) src Expr.var)
    (hp : Pool hn m P v b.env z d out) (c : Fin (a+1)) (t : Fin (width P (a+1))) :
    Rep v (merge (inputs m P (a+1)) b.env (values hn b c t)) z d (inputs m P (a+1)+P*17)
      (wires m P (a+1) src out c t) Expr.var := by
  intro k hk
  rw [wires, merge]
  split
  next h =>
    have hr := hx k h
    refine ⟨hr.lt, ?_, hr.depth⟩
    rw [hr.eval, Expr.eval, Expr.eval, merge, ite_eq_left h]
  next h =>
    let j : Fin (P*17) := ⟨k-inputs m P (a+1), by omega⟩
    have hr := hp j c t (by have := t.isLt; omega)
    refine ⟨hr.lt, ?_, hr.depth⟩
    rw [Expr.eval, merge, ite_eq_right h, values, dite_eq_left j.isLt]
    exact hr.eval

#print axioms batch_spec
#print axioms pool_spec
#print axioms wires_rep

end CCV.MixedBoot.Total
