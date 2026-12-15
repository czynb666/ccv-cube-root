import CCV.NamedCursor.Routing

namespace CCV.NamedCursor.Engine.Routing
open Encoding.Extra Encoding.Extra.Named NamedGraph
open Arithmetic (Ref binary_ref)
open VM (Tracks)

variable {D : Dims} {C : Context} {x : X} {a b j i : E} {U V : Words.Word}
  (H : Routing D C)
include H

theorem pick_tree {u v k : Nat} (hu : u < C.vm.cap) (hv : v < C.vm.cap) (hk : k < C.B)
    (h lo : Nat) (hs : lo + 2^h ≤ C.B) :
    C.vm.Calls (pk u v k lo (2^h)) (Words.Wire.pick (since C.m C.w C.n (C.atom u) (C.atom v))
      (candidate C.m C.w C.n (C.atom v)) h lo k) := by
  have bd := C.bounds
  induction h generalizing lo with
  | zero =>
    apply VM.enter H.pick rfl (by unfold Args.Small; dsimp only [pk]; omega)
    intro c b j
    exact Tracks.left (Nat.lt_succ_self 1) (H.candidate_at ⟨hv,rfl⟩ hk)
  | succ h ih =>
    have pos := Nat.two_pow_pos h
    apply VM.enter H.pick rfl (by unfold Args.Small; dsimp only [pk]; omega)
    intro c b j
    let x := frame (pk u v k lo (2^(h+1))) c b j
    have hd : 2^(h+1)/2 = 2^h := by rw [Nat.pow_succ]; omega
    have big : ¬ 2^(h+1) < 2 := by rw [Nat.pow_succ]; have := Nat.two_pow_pos h; omega
    have ll := ih lo (by rw [Nat.pow_succ] at hs; omega)
    have rr := ih (lo+2^h) (by rw [Nat.pow_succ] at hs; omega)
    let mid := fields.v+fields.w/2
    have ha : Ref C x fields.a (C.atom u) := ⟨hu,rfl⟩
    have hb : Ref C x fields.b (C.atom v) := ⟨hv,rfl⟩
    have e : (mid-1).eval C.vm.z x = lo+2^h-1 := congrArg (fun d => lo+d-1) hd
    have test := H.since_at (q := mid-1) ha hb (by rw [e]; rw [Nat.pow_succ] at hs; omega)
    rw [e, Nat.sub_add_cancel (show 1 ≤ lo+2^h by have := Nat.two_pow_pos h; omega)] at test
    rw [Words.Wire.pick]
    unfold Words.Wire.choose Dims.pickBody
    refine Tracks.right big (Tracks.or (Tracks.and test (Tracks.jump ?_))
      (Tracks.and (Tracks.neg test) (Tracks.jump ?_)))
    · change C.vm.Calls (pk u v k (lo+2^(h+1)/2) (2^(h+1)/2)) _
      rw [hd]; exact rr
    · change C.vm.Calls (pk u v k lo (2^(h+1)/2)) _
      rw [hd]; exact ll

theorem pick_at (ha : Ref C x a U) (hb : Ref C x b V) (hi : i.eval C.vm.z x < C.B) :
    C.vm.Tracks x (address C.m C.w C.n U V (i.eval C.vm.z x)) (D.pick a b i) := by
  have h := H.pick_tree ha.1 hb.1 hi C.k 0 (by rw [Nat.zero_add]; exact Nat.le_refl _)
  rw [ha.2,hb.2] at h
  apply Tracks.jump
  simp only [eval, pk, H.B]
  exact h

theorem pair_at (hj : j.eval C.vm.z x < C.B) (i : E) :
    C.vm.Tracks x (pairBit C.m C.w C.n (j.eval C.vm.z x) (i.eval C.vm.z x)) (D.pairBit j i) := by
  let cut := 3+(D.k+1)
  have hh : (D.k+1).eval C.vm.z x = bits C.m C.w C.n := congrArg (·+1) (H.k x)
  have he : cut.eval C.vm.z x = 3+bits C.m C.w C.n := congrArg (3+·) hh
  have bd : bits C.m C.w C.n ≤ C.B := C.bounds.2.1
  rw [pairBit, Dims.pairBit]
  split
  · next lt =>
    have h := Arithmetic.num_at (C := C) (x := x) 6 i
    unfold binary at h
    rw [MuxCursor.Bit.digit_testBit] at h
    exact Tracks.left lt h
  · next ge =>
    refine Tracks.right ge ?_
    split
    · next lt =>
      have h : (i-3).eval C.vm.z x = i.eval C.vm.z x - 3 := rfl
      rw [Words.Wire.low, ite_eq_left (by omega)]
      exact Tracks.left (show i.eval C.vm.z x < cut.eval C.vm.z x by omega)
        (H.pick_at (binary_ref hj) (H.left_ref hj) (i := i-3) (by omega))
    · next lt =>
      refine Tracks.right (show ¬ i.eval C.vm.z x < cut.eval C.vm.z x by omega) ?_
      have h : (i-cut).eval C.vm.z x = i.eval C.vm.z x - (3+bits C.m C.w C.n) :=
        congrArg (i.eval C.vm.z x - ·) he
      rw [Words.Wire.low, ← h]
      split
      · next ok =>
        refine Tracks.left (by rw [hh]; exact ok) ?_
        exact H.pick_at (binary_ref hj) (H.right_ref hj) (i := i-cut) (by omega)
      · next bad => exact Tracks.right (by rw [hh]; exact bad) (Tracks.lit false)

theorem query_at (hi : i.eval C.vm.z x < C.B) :
    C.vm.Tracks x (query C.m C.w C.n (i.eval C.vm.z x)) (D.pick (D.B+0) (D.B+1) i) := by
  have := C.bounds
  exact H.pick_at (H.column_ref (j := 0) (show 0 < 8*C.B by omega))
    (H.column_ref (j := 1) (show 1 < 8*C.B by omega)) hi

#print axioms pick_tree
#print axioms pair_at
#print axioms query_at

end CCV.NamedCursor.Engine.Routing
