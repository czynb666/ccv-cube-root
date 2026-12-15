import CCV.NamedCursor.Pick

namespace CCV.NamedCursor.Engine.Routing
open Encoding.Extra Encoding.Extra.Named NamedGraph TreeCursor
open VM (Tracks)

variable {D : Dims} {C : Context} {x : X} {a b j : E} (H : Routing D C)

def checked (a : Nat) (w : Words.Word) (j : Nat) :=
  if a.testBit j then w j else Words.Expr.not (w j)

theorem checked_eq {r n : Nat} (w : Words.Word) (hr : r < 2^n) :
    Encoding.eqWordConst n r w = Fold.tree true n (checked r w) := by
  rw [Encoding.eqWordConst, ite_eq_left hr]
  with_unfolding_all rfl

theorem check_at {u : Wire} {w : Words.Word} (a : E)
    (h : C.vm.Tracks x (w (j.eval C.vm.z x)) u) :
    C.vm.Tracks x (checked (a.eval C.vm.z x) w (j.eval C.vm.z x)) (check a j u) := by
  have e := Twig.eval_digit a j C.vm.z x
  rw [MuxCursor.Bit.digit_testBit] at e
  rw [checked]
  split
  · next ht => exact Tracks.right (by rw [e,ht]; exact Nat.lt_irrefl 1) h
  · next ht => exact Tracks.left (by rw [e,Bool.eq_false_iff.mpr ht]; exact Nat.zero_lt_one) (Tracks.neg h)

include H

theorem mask_at (ha : a.eval C.vm.z x < channels C.w C.n) :
    C.vm.Tracks x (Encoding.eqWordConst (bits C.m C.w C.n) (a.eval C.vm.z x) (query C.m C.w C.n))
      (range 5 a 0 0 (D.k+1)) := by
  unfold channels rows at ha
  have bd := C.bounds
  have hi : a.eval C.vm.z x < 2^(C.k+1) := by rw [Nat.pow_succ]; unfold Context.B at *; omega
  have law : C.LeavesAt D.leaves 5 (a.eval C.vm.z x) 0 0 (C.k+1)
      (checked (a.eval C.vm.z x) (query C.m C.w C.n)) := by
    refine ⟨by omega,?_⟩
    intro y r u v t j hr hu _ _ hj
    have hh (k : Nat) (hk : k ≤ 5) : ¬ r.eval C.vm.z y < k := by omega
    rw [← hu]
    exact Tracks.right (hh 1 (by decide)) (Tracks.right (hh 2 (by decide))
      (Tracks.right (hh 3 (by decide)) (Tracks.right (hh 4 (by decide))
        (Tracks.right (hh 5 (by decide)) (check_at u (H.query_at (i := j) (by omega)))))))
  rw [show bits C.m C.w C.n = C.k+1 from rfl, checked_eq _ hi]
  exact Context.fold_at H.fold law rfl rfl rfl rfl (congrArg (·+1) (H.k x))

theorem equal_rank (ha : a.eval C.vm.z x < C.B) (hb : b.eval C.vm.z x < C.B) :
    C.vm.Tracks x (Encoding.eqWordConst C.k (a.eval C.vm.z x) (rank C.m C.w C.n (b.eval C.vm.z x)))
      (range 4 a b 0 D.k) := by
  have bd := C.bounds
  have law : C.LeavesAt D.leaves 4 (a.eval C.vm.z x) (b.eval C.vm.z x) 0 C.k
      (checked (a.eval C.vm.z x) (rank C.m C.w C.n (b.eval C.vm.z x))) := by
    refine ⟨by omega,?_⟩
    intro y r u v t j hr hu hv _ hj
    have hh (k : Nat) (hk : k ≤ 4) : ¬ r.eval C.vm.z y < k := by omega
    rw [← hu, ← hv]
    exact Tracks.right (hh 1 (by decide)) (Tracks.right (hh 2 (by decide))
      (Tracks.right (hh 3 (by decide)) (Tracks.right (hh 4 (by decide))
        (Tracks.left (show r.eval C.vm.z y < 5 by omega)
          (check_at u (H.rank_at (a := v) (i := j) (by omega) (by omega)))))))
  rw [checked_eq _ ha]
  exact Context.fold_at H.fold law rfl rfl rfl rfl (H.k x)

theorem emit_at (ha : a.eval C.vm.z x < C.B) (b : E) (hj : j.eval C.vm.z x < C.B) :
    C.vm.Tracks x (emitBit C.m C.w C.n (a.eval C.vm.z x) (b.eval C.vm.z x) (j.eval C.vm.z x))
      (D.emit a b j) := Tracks.and (H.active_at hj) (Tracks.and (H.equal_rank ha hj) (H.pair_at hj b))

theorem emits (ha : a.eval C.vm.z x < C.B) (hb : b.eval C.vm.z x < C.vm.cap) :
    C.vm.Tracks x (Encoding.anyTree C.n (emitBit C.m C.w C.n (a.eval C.vm.z x) (b.eval C.vm.z x)))
      (range 0 a b 0 D.n) := by
  have bd := C.bounds
  have law : C.LeavesAt D.leaves 0 (a.eval C.vm.z x) (b.eval C.vm.z x) 0 C.n
      (emitBit C.m C.w C.n (a.eval C.vm.z x) (b.eval C.vm.z x)) := by
    refine ⟨by omega,?_⟩
    intro y r u v t j hr hu hv _ hj
    rw [← hu, ← hv]
    exact Tracks.left (show r.eval C.vm.z y < 1 by omega)
      (H.emit_at (a := u) (j := j) (by omega) v (by omega))
  exact Context.fold_at H.fold law rfl rfl rfl rfl (H.n x)

#print axioms mask_at
#print axioms emits

end CCV.NamedCursor.Engine.Routing
