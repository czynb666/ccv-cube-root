import CCV.NamedCursor.Accept
import CCV.NamedCursor.Front

namespace CCV.NamedCursor.Engine
open NamedGraph TreeCursor
open VM (Tracks)

namespace Dims
variable (D : Dims)
def stride := Front.Piece.stride D.m D.w D.n
def len := (D.w+D.n) * D.stride
def data := D.len + D.m
def description (p : E) :=
  let i := p / D.stride
  let j := p % D.stride
  fork .or (endAt (Front.Piece.source D.m D.w D.n i j).run) (range 0 i j 0 D.n)

def lane (p : E) :=
  branch p D.len (D.description p) <|
  branch p D.data (read D.cut (p-D.len)) <|
  branch p (D.data+1) D.accept (range 5 (p-(D.data+1)) 0 0 (D.k+1))

def table : Table where
  lane := D.lane fields.a
  fold := foldBody D.leaves fields
  pick := D.pickBody fields
  carry := carryBody D.sourceL D.sourceR fields
  count := countBody D.countLeaf fields

end Dims

namespace Routing
variable {D : Dims} {C : Context} {x : X} {p : E} (H : Routing D C)
include H

theorem stride_eq (x : X) : D.stride.eval C.vm.z x = Encoding.stride (bits C.m C.w C.n) := by
  change 3+(D.k.eval C.vm.z x+1)+(D.k.eval C.vm.z x+1) = _
  rw [H.k]; rfl

theorem len_eq (x : X) : D.len.eval C.vm.z x = length C.m C.w C.n := by
  change (D.w.eval C.vm.z x + D.n.eval C.vm.z x) * D.stride.eval C.vm.z x = _
  rw [H.w,H.n,H.stride_eq]; rfl

theorem data_eq (x : X) : D.data.eval C.vm.z x = dataLen C.m C.w C.n := by
  change D.len.eval C.vm.z x + D.m.eval C.vm.z x = _
  rw [H.len_eq,H.m]; rfl

theorem source_at (i j : E) : C.vm.Tracks x
    (if i.eval C.vm.z x < C.w then sourceBit C.m C.w C.n (i.eval C.vm.z x) (j.eval C.vm.z x)
       else .lit false) (endAt (Front.Piece.source D.m D.w D.n i j).run) := by
  have ht := Front.Piece.tracks_source (z := C.vm.z) (x := x) D.m D.w D.n i j
  dsimp only at ht
  rw [H.m,H.w,H.n,← C.cut] at ht
  apply Tracks.leaf
  intro c b j h hc
  exact ht.gate c b j hc True.intro

theorem description_at (hp : p.eval C.vm.z x < length C.m C.w C.n) :
    C.vm.Tracks x (description C.m C.w C.n (p.eval C.vm.z x)) (D.description p) := by
  let s := Encoding.stride (bits C.m C.w C.n)
  have hs : s = 3+(C.k+1)+(C.k+1) := rfl
  have pos : 0 < s := by omega
  have bd := C.bounds
  change p.eval C.vm.z x < (C.w+C.n)*s at hp
  have hi : (p/D.stride).eval C.vm.z x = p.eval C.vm.z x / s :=
    congrArg (p.eval C.vm.z x / ·) (H.stride_eq x)
  have hj : (p%D.stride).eval C.vm.z x = p.eval C.vm.z x % s :=
    congrArg (p.eval C.vm.z x % ·) (H.stride_eq x)
  have lt := (Nat.div_lt_iff_lt_mul pos).mpr hp
  have rem := Nat.mod_lt (p.eval C.vm.z x) pos
  change C.vm.Tracks x (rowBit C.m C.w C.n (p.eval C.vm.z x / s) (p.eval C.vm.z x % s)) _
  rw [← hi,← hj]
  exact Tracks.or (H.source_at _ _) (H.emits (by omega) (by omega))

theorem lane_at (hp : p.eval C.vm.z x < lanes C.m C.w C.n) :
    C.vm.Tracks x (signal C.m C.w C.n C.s (p.eval C.vm.z x)) (D.lane p) := by
  rw [signal, Dims.lane]
  split
  · next h => exact Tracks.left (by rw [H.len_eq]; exact h) (H.description_at h)
  refine Tracks.right (by rw [H.len_eq]; assumption) ?_
  split
  · next h =>
    have he : (p-D.len).eval C.vm.z x = p.eval C.vm.z x - length C.m C.w C.n :=
      congrArg (p.eval C.vm.z x - ·) (H.len_eq x)
    rw [← he]
    exact Tracks.left (by rw [H.data_eq]; exact h) (Tracks.var D.cut _ (H.cut x))
  · next h =>
    refine Tracks.right (by rw [H.data_eq]; exact h) ?_
    have he : (D.data+1).eval C.vm.z x = dataLen C.m C.w C.n+1 := congrArg (·+1) (H.data_eq x)
    split
    · exact Tracks.left (by omega) (H.accept_at x)
    · have hj : (p-(D.data+1)).eval C.vm.z x = p.eval C.vm.z x - (dataLen C.m C.w C.n+1) :=
        congrArg (p.eval C.vm.z x - ·) he
      rw [← hj]
      unfold lanes at hp
      exact Tracks.right (by omega) (H.mask_at (by omega))

end Routing

def startLane {α : Type} [OfNat α 0] (i : α) : Args α := ⟨0,0,i,0,0,0,0,0⟩

theorem interpret (D : Dims) (C : Context) (fit : D.Fits C) (load : Fin 11 → E)
    (he : C.vm.machine = D.table.loop load) {i : Nat} (hv : i < lanes C.m C.w C.n) (hi : i < C.vm.cap) :
    C.vm.Calls (startLane i) (signal C.m C.w C.n C.s i) := by
  have h : C.vm = ⟨D.table.loop load,C.vm.r,C.vm.z,C.vm.cut⟩ := by rw [← he]
  have offer := D.table.offers load C.vm.r C.vm.z C.vm.cut
  dsimp only at offer
  rw [← h] at offer
  obtain ⟨lane,fold,pick,carry,count⟩ := offer
  have H : Routing D C := ⟨⟨fit, carry, count⟩, fold, pick⟩
  apply VM.enter lane rfl (by unfold Args.Small; dsimp only [startLane]; omega)
  intro c b j
  exact H.lane_at (p := fields.a) (x := frame (startLane i) c b j) hv

#print axioms Routing.lane_at
#print axioms interpret

end CCV.NamedCursor.Engine
