import CCV.NamedCursor.Record

namespace CCV.NamedCursor.Engine.Routing
open Encoding.Extra Encoding.Extra.Named
open Arithmetic (Ref binary_ref)
open VM (Tracks)

variable {D : Dims} {C : Context} {x : X} {a b : E} {u v : Nat} (H : Routing D C)
include H

theorem below_at (ha : Ref C x a (col C.m C.w C.n u))
    (hb : b.eval C.vm.z x = v) (hv : v < C.B) :
    C.vm.Tracks x (below C.m C.w C.n u v) (D.below a b) := by
  rw [← hb]
  exact Tracks.neg (H.le_at (binary_ref (by rwa [hb])) ha)

theorem wire_range (x : X) : C.vm.Tracks x
    (Encoding.allTree C.w (fun i => below C.m C.w C.n (2+i) C.m)) (range 2 0 0 0 D.w) := by
  have bd := C.bounds
  have law : C.LeavesAt D.leaves 2 0 0 0 C.w (fun i => below C.m C.w C.n (2+i) C.m) := by
    refine ⟨by omega,?_⟩
    intro y r u v t j hr _ _ _ hj
    have hl : (2+j).eval C.vm.z y < 8*C.B := by change 2 + j.eval C.vm.z y < _; omega
    exact Tracks.right (show ¬r.eval C.vm.z y < 1 by omega)
      (Tracks.right (show ¬r.eval C.vm.z y < 2 by omega)
        (Tracks.left (show r.eval C.vm.z y < 3 by omega) (H.below_at (H.column_ref hl) (H.m y) (by omega))))
  exact Context.fold_at H.fold law rfl rfl rfl rfl (H.w x)

theorem pair_range (x : X) : C.vm.Tracks x
    (Encoding.allTree C.n (fun j => .and (below C.m C.w C.n (left C.w j) C.w)
      (below C.m C.w C.n (right C.w C.n j) C.w))) (range 3 0 0 0 D.n) := by
  have bd := C.bounds
  have law : C.LeavesAt D.leaves 3 0 0 0 C.n (fun j => .and (below C.m C.w C.n (left C.w j) C.w)
      (below C.m C.w C.n (right C.w C.n j) C.w)) := by
    refine ⟨by omega,?_⟩
    intro y r u v t j hr _ _ _ hj
    have hh (k : Nat) (hk : k ≤ 3) : ¬ r.eval C.vm.z y < k := by omega
    have lt : j.eval C.vm.z y < C.B := by omega
    exact Tracks.right (hh 1 (by decide)) (Tracks.right (hh 2 (by decide))
      (Tracks.right (hh 3 (by decide)) (Tracks.left (show r.eval C.vm.z y < 4 by omega)
        (Tracks.and (H.below_at (H.left_ref lt) (H.w y) (by omega))
          (H.below_at (H.right_ref lt) (H.w y) (by omega))))))
  exact Context.fold_at H.fold law rfl rfl rfl rfl (H.n x)

theorem accept_at (x : X) : C.vm.Tracks x (accept C.m C.w C.n C.s) D.accept := by
  have bd := C.bounds
  have hn := binary_ref (C := C) (a := D.n) (x := x) (by rw [H.n]; omega)
  rw [H.n] at hn
  exact Tracks.and (Tracks.and (Tracks.and
    (H.le_at (H.column_ref (j := 0) (show 0 < 8*C.B by omega)) hn)
    (H.below_at (H.column_ref (j := 1) (show 1 < 8*C.B by omega)) (H.w x) (by omega)))
    (Tracks.and (H.wire_range x) (H.pair_range x))) (H.fits_at x)

#print axioms accept_at

end CCV.NamedCursor.Engine.Routing
