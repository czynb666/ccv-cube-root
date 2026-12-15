import CCV.NamedCursor.Atoms

namespace CCV.NamedCursor.Engine
open Encoding.Counter Encoding.Extra Encoding.Extra.Named
open VM (Tracks)

def Context.event (C : Context) (r i : Nat) : Words.Expr :=
  if r < 1 then active C.m C.w C.n i else .lit (decide (i < C.s))
def Context.sum (C : Context) (r n : Nat) := sumBits C.k n (C.event r)

namespace Arithmetic
variable {D : Dims} {C : Context} {x : X} {a b i : E} {u v : Nat} (H : Arithmetic D C)
include H

theorem event_at (x : X) (q j : E) (hq : q.eval C.vm.z x = u) (hj : j.eval C.vm.z x < C.B) :
    C.vm.Tracks x (C.event u (j.eval C.vm.z x)) (D.countLeaf q j) := by
  rw [Context.event,← hq]
  split
  · next h => exact Tracks.left h (H.active_at hj)
  · next h =>
    refine Tracks.right h ?_
    by_cases he : j.eval C.vm.z x < C.s
    · rw [decide_eq_true he]; exact Tracks.left (by rw [H.s]; exact he) (Tracks.lit true)
    · rw [decide_eq_false he]; exact Tracks.right (by rw [H.s]; exact he) (Tracks.lit false)

theorem sum_sources (hu : u < C.vm.cap) (hv : v ≤ C.B) :
    let t := tree C.k v (C.event u)
    C.Sources D.sourceL D.sourceR 1 u v t.1 t.2 := by
  have bd := C.bounds
  have rt := Context.count_tree H.counter hu (H.event_at (u := u)) C.k v 0 (Nat.le_refl _) (by omega)
  intro t
  refine ⟨by omega,?_⟩
  intro x r a b i hr ha hb hi
  have pair := rt.at_pair (x := x) (k := a) (u := b) (v := 0) (d := D.B) ha hb rfl (H.B x)
  simp only [Nat.zero_add] at pair
  have h₁ : ¬r.eval C.vm.z x < 1 := by omega
  have h₂ : r.eval C.vm.z x < 2 := by omega
  exact ⟨Tracks.right h₁ (Tracks.left h₂ (pair.1 i hi)), Tracks.right h₁ (Tracks.left h₂ (pair.2 i hi))⟩

theorem sum_at (ha : a.eval C.vm.z x = u) (hb : b.eval C.vm.z x = v)
    (hu : u < C.vm.cap) (hv : v ≤ C.B) (hi : i.eval C.vm.z x < C.B) :
    C.vm.Tracks x (C.sum u v (i.eval C.vm.z x)) (D.sum a b i) := by
  have rt := Context.count_tree H.counter hu (H.event_at (u := u)) C.k v 0 (Nat.le_refl _) (by omega)
  have pair := rt.at_pair (x := x) (k := a) (u := b) (v := 0) (d := D.B) ha hb rfl (H.B x)
  simp only [Nat.zero_add] at pair
  exact Tracks.xor (Tracks.xor (pair.1 i hi) (pair.2 i hi))
    (Context.carry_at (u := 1) H.carry (H.sum_sources hu hv) (H.B x) rfl ha hb
      (Nat.le_of_lt hi) (Tracks.lit false))

theorem rank_sources (hu : u ≤ C.B) :
    C.Sources D.sourceL D.sourceR 2 u 0 (binary C.w) (C.sum 0 u) := by
  have bd := C.bounds
  refine ⟨by omega,?_⟩
  intro x r a b i hr ha _ hi
  have h₁ : ¬r.eval C.vm.z x < 1 := by omega
  have h₂ : ¬r.eval C.vm.z x < 2 := by omega
  have h₃ : r.eval C.vm.z x < 3 := by omega
  have nw := num_at (C := C) (x := x) D.w i
  rw [H.w] at nw
  exact ⟨Tracks.right h₁ (Tracks.right h₂ (Tracks.left h₃ nw)),
    Tracks.right h₁ (Tracks.right h₂ (Tracks.left h₃ (H.sum_at (a := 0) rfl ha (by omega) hu hi)))⟩

theorem rank_at (ha : a.eval C.vm.z x ≤ C.B) (hi : i.eval C.vm.z x < C.B) :
    C.vm.Tracks x (rank C.m C.w C.n (a.eval C.vm.z x) (i.eval C.vm.z x)) (D.rank a i) := by
  have bd := C.bounds
  have nw := num_at (C := C) (x := x) D.w i
  rw [H.w] at nw
  exact Tracks.xor (Tracks.xor nw (H.sum_at (a := 0) (u := 0) rfl rfl (by omega) ha hi))
    (Context.carry_at (u := 2) (w := 0) H.carry (H.rank_sources ha) (H.B x) rfl rfl rfl
      (Nat.le_of_lt hi) (Tracks.lit false))

theorem fit_sources : C.Sources D.sourceL D.sourceR 3 0 0 (C.sum 1 C.n) (Words.invWord (C.sum 0 C.n)) := by
  have bd := C.bounds
  refine ⟨by omega,?_⟩
  intro x r a b i hr _ _ hi
  have h₁ : ¬r.eval C.vm.z x < 1 := by omega
  have h₂ : ¬r.eval C.vm.z x < 2 := by omega
  have h₃ : ¬r.eval C.vm.z x < 3 := by omega
  exact ⟨Tracks.right h₁ (Tracks.right h₂ (Tracks.right h₃
    (H.sum_at (a := 1) rfl (H.n x) (by omega) (by omega) hi))),
    Tracks.right h₁ (Tracks.right h₂ (Tracks.right h₃
    (Tracks.neg (H.sum_at (a := 0) rfl (H.n x) (by omega) (by omega) hi))))⟩

theorem fits_at (x : X) : C.vm.Tracks x
    (Encoding.Counter.fits C.k C.n C.s (active C.m C.w C.n)) D.fits := by
  have hi : (D.k+1).eval C.vm.z x = C.k+1 := congrArg (· + 1) (H.k x)
  have hb : (D.k+1).eval C.vm.z x ≤ C.B := by rw [hi]; exact C.bounds.2.1
  have h := Context.carry_at (u := 3) (v := 0) (w := 0) H.carry H.fit_sources (H.B x)
    rfl rfl rfl hb (Tracks.lit true)
  rw [hi] at h
  exact h

#print axioms rank_at
#print axioms fits_at

end Arithmetic
end CCV.NamedCursor.Engine
