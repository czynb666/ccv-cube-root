import CCV.NamedCursor.Sums
import CCV.NamedCursor.Range

namespace CCV.NamedCursor.Engine
open Encoding.Extra Encoding.Extra.Named IndexExpr TreeCursor
open VM (Tracks)

def pk {α : Type} [OfNat α 2] [OfNat α 0] (a b i lo d : α) : Args α := ⟨2,0,a,b,i,lo,d,0⟩

def check (a j : E) (u : Wire) := branch (Twig.digit a j) 1 (neg u) u

namespace Dims
variable (D : Dims)

def pick (a b i : E) := jump (pk a b i 0 D.B)
def hit (a b j : E) := fork .and (neg (D.cmp a j))
  (fork .and (D.active j) (fork .or (D.same b (D.lhs j)) (D.same b (D.rhs j))))
def candidate (b lo i : E) :=
  let q := lo-1
  branch lo 1 (branch i 1 (lit false) (D.atom b (i-1)))
    (branch q D.n (branch i 1 (neg (D.same b (D.lhs q))) (D.rank q (i-1))) (number 0 i))

def pickBody (p : Args E) :=
  let d := p.w/2
  let mid := p.v+d
  let test := range 1 p.a p.b (mid-1) D.n
  let next := fun i => jump (pk p.a p.b p.u i d)
  branch p.w 2 (D.candidate p.b p.v p.u)
    (fork .or (fork .and test (next mid)) (fork .and (neg test) (next p.v)))

def pairBit (j k : E) :=
  let cut := 3+(D.k+1)
  branch k 3 (number 6 k) (branch k cut (D.pick j (D.lhs j) (k-3))
    (branch (k-cut) (D.k+1) (D.pick j (D.rhs j) (k-cut)) (lit false)))

def emit (a b j : E) := fork .and (D.active j)
  (fork .and (range 4 a j 0 D.k) (D.pairBit j b))

def below (col limit : E) := neg (D.cmp limit col)
def leaves : Leaves := fun r a b t j =>
  branch r 1 (D.emit a b j) <|
  branch r 2 (branch j t (lit false) (D.hit a b j)) <|
  branch r 3 (D.below (D.B+(2+j)) D.m) <|
  branch r 4 (fork .and (D.below (D.lhs j) D.w) (D.below (D.rhs j) D.w)) <|
  branch r 5 (check a j (D.rank b j)) (check a j (D.pick (D.B+0) (D.B+1) j))

def accept :=
  let bounds := fork .and (D.cmp (D.B+0) D.n) (D.below (D.B+1) D.w)
  fork .and (fork .and bounds (fork .and (range 2 0 0 0 D.w) (range 3 0 0 0 D.n))) D.fits

end Dims

structure Routing (D : Dims) (C : Context) extends Arithmetic D C where
  fold : C.vm.Offers 1 (foldBody D.leaves fields)
  pick : C.vm.Offers 2 (D.pickBody fields)

namespace Routing
open Arithmetic (Ref binary_ref)
variable {D : Dims} {C : Context} {x : X} {a b j q i : E} {U V : Words.Word} (H : Routing D C)
include H

theorem hit_at (ha : Ref C x a U) (hb : Ref C x b V) (hj : j.eval C.vm.z x < C.B) :
    C.vm.Tracks x (hit C.m C.w C.n U V (j.eval C.vm.z x)) (D.hit a b j) :=
  Tracks.and (Tracks.neg (H.le_at ha (binary_ref hj))) (Tracks.and (H.active_at hj)
    (Tracks.or (H.same_at hb (H.left_ref hj)) (H.same_at hb (H.right_ref hj))))

theorem since_at (ha : Ref C x a U) (hb : Ref C x b V) (hq : q.eval C.vm.z x < C.B) :
    C.vm.Tracks x (since C.m C.w C.n U V (q.eval C.vm.z x + 1)) (range 1 a b q D.n) := by
  have bd := C.bounds
  have law : C.LeavesAt D.leaves 1 (a.eval C.vm.z x) (b.eval C.vm.z x) (q.eval C.vm.z x) C.n
      (fun j => if q.eval C.vm.z x ≤ j then hit C.m C.w C.n U V j else .lit false) := by
    refine ⟨⟨by omega,ha.1,hb.1,by omega,by omega⟩,?_⟩
    intro y r u v t j hr hu hv ht hj
    have l : Ref C y u U := by rw [Ref, hu]; exact ha
    have right : Ref C y v V := by rw [Ref, hv]; exact hb
    refine Tracks.right (show ¬ r.eval C.vm.z y < 1 by omega)
      (Tracks.left (show r.eval C.vm.z y < 2 by omega) ?_)
    split
    · exact Tracks.right (by omega) (H.hit_at l right (by omega))
    · exact Tracks.left (by omega) (Tracks.lit false)
  exact Context.fold_at H.fold law rfl rfl rfl rfl (H.n x)

theorem candidate_at (hb : Ref C x b V) (hi : i.eval C.vm.z x < C.B) :
    C.vm.Tracks x (candidate C.m C.w C.n V (q.eval C.vm.z x) (i.eval C.vm.z x))
      (D.candidate b q i) := by
  have bd := C.bounds
  cases e : q.eval C.vm.z x with
  | zero =>
    refine Tracks.left (by rw [e]; exact Nat.zero_lt_one) ?_
    cases s : i.eval C.vm.z x with
    | zero => exact Tracks.left (by rw [s]; exact Nat.zero_lt_one) (Tracks.lit false)
    | succ j =>
      have h := H.atom_at (x := x) b (i-1)
      rw [hb.2,show (i-1).eval C.vm.z x = j from congrArg (· - 1) s] at h
      exact Tracks.right (by rw [s]; exact Nat.not_lt.mpr (Nat.succ_pos _)) h
  | succ t =>
    refine Tracks.right (by rw [e]; exact Nat.not_lt.mpr (Nat.succ_pos _)) ?_
    have he : (q-1).eval C.vm.z x = t := congrArg (· - 1) e
    rw [candidate]
    split
    · next lt =>
      refine Tracks.left (by rw [he,H.n]; exact lt) ?_
      cases s : i.eval C.vm.z x with
      | zero =>
        have h := H.left_ref (j := q-1) (x := x) (by omega)
        have hh := H.same_at hb h
        rw [he] at hh
        exact Tracks.left (by rw [s]; exact Nat.zero_lt_one) (Tracks.neg hh)
      | succ j =>
        have sub : (i-1).eval C.vm.z x = j := congrArg (· - 1) s
        have h := H.rank_at (x := x) (a := q-1) (i := i-1) (by omega) (by omega)
        rw [he, sub] at h
        exact Tracks.right (by rw [s]; exact Nat.not_lt.mpr (Nat.succ_pos _)) h
    · next lt => exact Tracks.right (by rw [he,H.n]; exact lt) (Arithmetic.num_at 0 i)

#print axioms since_at
#print axioms candidate_at

end Routing
end CCV.NamedCursor.Engine
