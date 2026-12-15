import CCV.NamedCursor.Carry
import CCV.NamedCursor.Counter
import CCV.MuxCursor.Bit

namespace CCV.NamedCursor.Engine
open Encoding.Extra Encoding.Extra.Named TreeCursor
open VM (Tracks)

def number (a i : E) := endAt (Twig.bit (Twig.digit a i))

namespace Dims
variable (D : Dims)

def column (j i : E) := read D.cut (D.m + D.k*j+i)
def atom (a i : E) := branch a D.B (number a i) (D.column (a-D.B) i)
def lhs (j : E) := D.B + (2+D.w+j)
def rhs (j : E) := D.B + (2+D.w+D.n+j)

def sum (a b i : E) :=
  let t := counter a b 0 D.B
  addAt D.B 1 a b i (t.1 i) (t.2 i)

/-- The four carry clients are atomic comparisons, the two counter words,
    a source count plus a rank, and the final capacity comparison. -/
def sourceL : Source := fun r a b i => branch r 1 (D.atom b i) <|
  branch r 2 ((counter a b 0 D.B).1 i) <| branch r 3 (number D.w i) (D.sum 1 D.n i)
def sourceR : Source := fun r a b i => branch r 1 (neg (D.atom a i)) <|
  branch r 2 ((counter a b 0 D.B).2 i) <| branch r 3 (D.sum 0 a i) (neg (D.sum 0 D.n i))

def cmp (a b : E) := carryAt D.B 0 a b D.k (lit true)
def same (a b : E) := fork .and (D.cmp a b) (D.cmp b a)
def active (j : E) := neg (D.same (D.lhs j) (D.rhs j))
def countLeaf (r j : E) := branch r 1 (D.active j) (branch j D.s (lit true) (lit false))
def rank (a i : E) := addAt D.B 2 a 0 i (number D.w i) (D.sum 0 a i)
def fits := carryAt D.B 3 0 0 (D.k+1) (lit true)

end Dims

structure Arithmetic (D : Dims) (C : Context) extends D.Fits C where
  carry : C.vm.Offers 3 (carryBody D.sourceL D.sourceR fields)
  counter : C.vm.Offers 4 (countBody D.countLeaf fields)

def Context.atom (C : Context) (i : Nat) :=
  if i < C.B then binary i else col C.m C.w C.n (i-C.B)

namespace Arithmetic
variable {D : Dims} {C : Context} {x : X} {a b j : E} {u v : Nat} (H : Arithmetic D C)

theorem num_at (a i : E) : C.vm.Tracks x (binary (a.eval C.vm.z x) (i.eval C.vm.z x)) (number a i) :=
  Tracks.leaf (Twig.tracks_bit _ (Twig.eval_digit ..))

include H

theorem col_at (j i : E) : C.vm.Tracks x
    (col C.m C.w C.n (j.eval C.vm.z x) (i.eval C.vm.z x)) (D.column j i) := by
  have h := Tracks.var (A := C.vm) D.cut (D.m+D.k*j+i) (H.cut x)
  change C.vm.Tracks x (.var (D.m.eval C.vm.z x + D.k.eval C.vm.z x * j.eval C.vm.z x +
    i.eval C.vm.z x)) _ at h
  rw [H.m,H.k] at h
  exact h

theorem atom_at (a i : E) : C.vm.Tracks x
    (C.atom (a.eval C.vm.z x) (i.eval C.vm.z x)) (D.atom a i) := by
  unfold Context.atom
  split
  · next h => exact Tracks.left (by rw [H.B]; exact h) (num_at a i)
  · next h =>
    refine Tracks.right (by rw [H.B]; exact h) ?_
    have he : (a-D.B).eval C.vm.z x = a.eval C.vm.z x-C.B := congrArg (a.eval C.vm.z x - ·) (H.B x)
    rw [← he]; exact H.col_at _ _

theorem cmp_source (hu : u < C.vm.cap) (hv : v < C.vm.cap) :
    C.Sources D.sourceL D.sourceR 0 u v (C.atom v) (Words.invWord (C.atom u)) := by
  refine ⟨⟨Nat.zero_lt_of_lt hu,hu,hv⟩,?_⟩
  intro x r a b i hr ha hb _
  have h : r.eval C.vm.z x < 1 := by omega
  rw [← ha,← hb]
  exact ⟨Tracks.left h (H.atom_at b i), Tracks.left h (Tracks.neg (H.atom_at a i))⟩

theorem cmp_at (ha : a.eval C.vm.z x < C.vm.cap) (hb : b.eval C.vm.z x < C.vm.cap) :
    C.vm.Tracks x (Words.ule C.k C.k (C.atom (a.eval C.vm.z x)) (C.atom (b.eval C.vm.z x)))
      (D.cmp a b) := by
  have t := Context.carry_at (x := x) (i := D.k) (u := 0) (v := a) (w := b)
    H.carry (H.cmp_source ha hb) (H.B x) rfl rfl rfl (by rw [H.k]; exact Nat.le_of_lt C.bounds.2.1)
    (Tracks.lit true)
  rw [H.k] at t
  exact t

def Ref (C : Context) (x : X) (a : E) (U : Words.Word) :=
  a.eval C.vm.z x < C.vm.cap ∧ C.atom (a.eval C.vm.z x) = U

omit H in
theorem binary_ref (ha : a.eval C.vm.z x < C.B) : Ref C x a (binary (a.eval C.vm.z x)) := by
  have := C.bounds
  exact ⟨by omega, ite_eq_left ha⟩

theorem column_ref (hi : j.eval C.vm.z x < 8*C.B) : Ref C x (D.B+j) (col C.m C.w C.n (j.eval C.vm.z x)) := by
  have := C.bounds
  change D.B.eval C.vm.z x + j.eval C.vm.z x < C.vm.cap ∧
    C.atom (D.B.eval C.vm.z x + j.eval C.vm.z x) = _
  rw [H.B]
  exact ⟨by omega, by rw [Context.atom, ite_eq_right (by omega), Nat.add_sub_cancel_left]⟩

variable {U V : Words.Word}
theorem le_at (ha : Ref C x a U) (hb : Ref C x b V) :
    C.vm.Tracks x (Words.ule C.k C.k U V) (D.cmp a b) := by
  rw [← ha.2,← hb.2]; exact H.cmp_at ha.1 hb.1

theorem same_at (ha : Ref C x a U) (hb : Ref C x b V) :
    C.vm.Tracks x (Named.same C.k U V) (D.same a b) :=
  Tracks.and (H.le_at ha hb) (H.le_at hb ha)

theorem left_ref (hj : j.eval C.vm.z x < C.B) : Ref C x (D.lhs j) (lhs C.m C.w C.n (j.eval C.vm.z x)) := by
  have := C.bounds
  have he : (2+D.w+j).eval C.vm.z x = left C.w (j.eval C.vm.z x) := by
    change 2 + D.w.eval C.vm.z x + j.eval C.vm.z x = _
    rw [H.w]; rfl
  unfold lhs
  rw [← he]
  exact H.column_ref (by rw [he]; unfold left; omega)

theorem right_ref (hj : j.eval C.vm.z x < C.B) : Ref C x (D.rhs j) (rhs C.m C.w C.n (j.eval C.vm.z x)) := by
  have := C.bounds
  have he : (2+D.w+D.n+j).eval C.vm.z x = right C.w C.n (j.eval C.vm.z x) := by
    change 2 + D.w.eval C.vm.z x + D.n.eval C.vm.z x + j.eval C.vm.z x = _
    rw [H.w,H.n]; rfl
  unfold rhs
  rw [← he]
  exact H.column_ref (by rw [he]; unfold right; omega)

theorem active_at (hj : j.eval C.vm.z x < C.B) :
    C.vm.Tracks x (active C.m C.w C.n (j.eval C.vm.z x)) (D.active j) :=
  Tracks.neg (H.same_at (H.left_ref hj) (H.right_ref hj))

#print axioms active_at

end Arithmetic
end CCV.NamedCursor.Engine
