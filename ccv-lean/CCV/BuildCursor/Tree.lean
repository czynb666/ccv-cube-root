import CCV.BuildCursor.Compose
import CCV.BuildCursor.Find
import CCV.BuildCursor.PostGate

namespace CCV.BuildCursor
open Sharing IndexExpr

def switch (j k : E) (x y : Wire) : Wire := .iteLt j.wk k.wk x y

theorem switch_ok {z i : Nat} {x y : Wire} {X Y : Bus} (j k : E)
    (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    BusOK z i (switch j k x y) (if val z i j < val z i k then X else Y) := by
  intro t
  change (if wireVal z i j.wk t < wireVal z i k.wk t then wireVal z i x t else
    wireVal z i y t) = _
  simp only [wk, hx t, hy t, apply_ite (fun f : Bus => f t)]

/-- Physical merges must have constant length and a result layout that
    depends only on the merge's own base, not on either operand. -/
structure Merge where
  width : E
  roots : E → Wire
  build : Wire → Wire → Plan Wire

structure Merge.Law (z i : Nat) (d : Merge) (join : Bus → Bus → Build Bus)
    (out : Nat → Bus) : Prop where
  size : ∀ x y b, (join x y b).size = val z i d.width
  addr : ∀ x y b, (join x y b).out = out b
  roots : ∀ b, BusOK z i (d.roots b) (out (val z i b))
  localCode : ∀ {x y X Y}, BusOK z i x X → BusOK z i y Y →
    Models z i (BusOK z i) (d.build x y) (join X Y)

namespace Merge

def result (d : Merge) (T stop : E) (alias : Wire) : Wire :=
  switch T 2 alias (d.roots (stop-d.width))

def source (n : E) (e : Wire) (f : E → Wire) (a : E) := switch a n (f a) e

def selected (d : Merge) (n : E) (e : Wire) (f : E → Wire) (b k u a : E) : Block Wire :=
  let start := b + k*d.width
  let x := d.result u (start-(u-1)*d.width) (source n e f a)
  let y := d.result u start (source n e f (a+u))
  d.build x y start

/-- `T` denotes the number of padded leaves, not the height. Neither the
    compilation nor the compiled loop is unrolled to the parameter size. -/
def tree (d : Merge) (T n : E) (e : Wire) (f : E → Wire) : Plan Wire := fun b =>
  let size := (T-1)*d.width
  ⟨size, d.result T (b+size) (source n e f 0), fun j =>
    let k := j/d.width
    (d.selected n e f b k (Post.half T k) (Post.first T k)).emit (j%d.width)⟩

variable {d : Merge} {join : Bus → Bus → Build Bus} {out : Nat → Bus} {z i t : Nat}
  {T : E} {e : Wire} {f : E → Wire} {empty : Bus} {F : Nat → Bus}

theorem Law.result {x : Wire} {X : Bus} (hd : d.Law z i join out) (T stop : E)
    (hx : BusOK z i x X) : BusOK z i (d.result T stop x)
      (Post.result (val z i T) (val z i d.width) (val z i stop) out X) :=
  switch_ok _ _ hx (hd.roots _)

theorem source_ok (n : E) (he : BusOK z i e empty) (hf : Table z i (BusOK z i) f F) (a : E) :
    BusOK z i (source n e f a) (Post.leaf (val z i n) empty F (val z i a)) :=
  switch_ok _ _ (hf a) he

theorem Law.selected_gate (hd : d.Law z i join out) (n : E) (he : BusOK z i e empty)
    (hf : Table z i (BusOK z i) f F) (b k u a j : E) {r : Nat} (hi : i < (z+2)^r)
    (hit : Post.Hit (2^t) (val z i k) (val z i u) (val z i a)) (hj : val z i j < val z i d.width) :
    ((d.selected n e f b k u a).emit j r).Spec z i
      ((wordTreeB join empty t (val z i n) F (val z i b)).gate
        (val z i k * val z i d.width + val z i j)) := by
  rw [Post.hit_gate hd.size hd.addr hit hj]
  let start := b + k*d.width
  have hx := hd.result u (start-(u-1)*d.width) (source_ok n he hf a)
  have hy := hd.result u start (source_ok n he hf (a+u))
  exact (hd.localCode hx hy start).gate j r hi (by rw [hd.size]; exact hj)

theorem Law.tree (hd : d.Law z i join out) (hT : val z i T = 2^t) (n : E)
    (he : BusOK z i e empty) (hf : Table z i (BusOK z i) f F) :
    Models z i (BusOK z i) (d.tree T n e f) (wordTreeB join empty t (val z i n) F) := by
  intro b
  have size : val z i ((T-1)*d.width) = wordTreeN t (val z i d.width) := by
    change (val z i T-1)*val z i d.width = _
    rw [hT]; rfl
  refine ⟨size.trans (wordTreeB_size hd.size ..).symm, ?_, ?_⟩
  · rw [Post.tree_result hd.size hd.addr, ← size, ← hT]
    exact hd.result T (b+(T-1)*d.width) (source_ok n he hf 0)
  · intro j r hi hj
    rw [wordTreeB_size hd.size] at hj
    obtain ⟨hk, hm, _, _⟩ := parB_decode (k := 2^t-1) (n := val z i d.width)
      0 (fun _ => pureB ()) hj
    let k := j/d.width
    have hits : ∃ u a, Post.Hit (val z i T) (val z i k) u a := by
      rw [hT]; exact Post.hit_exists hk
    have hit := Post.locate T k z (arg i) hits
    change Post.Hit (val z i T) _ _ _ at hit
    rw [hT] at hit
    have H := hd.selected_gate n he hf b k (Post.half T k) (Post.first T k) (j%d.width) hi hit hm
    have eq : val z i k * val z i d.width + val z i (j%d.width) = val z i j := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod ..
    rw [eq] at H
    exact H

#print axioms Law.selected_gate
#print axioms Law.tree

end Merge
end CCV.BuildCursor
