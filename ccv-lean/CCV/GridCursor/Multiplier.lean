import CCV.GridCursor.Core

namespace CCV.GridCursor
open BuildCursor Sharing

/-- The root is the last adder, or the shared false gate at the base when
    the covering tree has no internal nodes. Neither uses the input buses. -/
theorem mulWord_layout (H w : Nat) (ht : 2*w ≤ 2^H) (x y : Bus) (b : Nat) :
    (mulWordB H H w x y b).out =
      Post.result (2^H) (addN H (2*w)) (b + mulWordN H H w)
        (fun a => (addB H (2*w) id id a).out) (fun _ => b) := by
  have hz (a : Nat) : (treeLitB false a).size = 1 := rfl
  simp only [mulWordB, seqB, parB, sumTreeB, hz]
  rw [Post.tree_result (addB_size H (2*w)) (out := fun a => (addB H (2*w) id id a).out)
    (fun _ _ _ => rfl)]
  simp only [Post.result, mulWordN, sumTreeN, Nat.add_assoc]
  split
  · rw [show w = 0 by omega]
    rfl
  · rfl

private def mulMerge (P W : E) : Merge :=
  let d := adder P (2*W)
  let n := mulSize P P W
  ⟨n, fun b => d.result P (b+n) b.wk, mulWord P P W⟩

private theorem mulMerge_law {z i H : Nat} {P : E} (W : E) (hp : val z i P = 2^H)
    (ht : 2*val z i W ≤ 2^H) : (mulMerge P W).Law z i (mulWordB H H (val z i W))
      (fun b => (mulWordB H H (val z i W) id id b).out) := by
  have hs := mulSize_eq W hp hp
  refine ⟨fun x y b => (mulWordB_size H H (val z i W) x y b).trans hs.symm, ?_, ?_,
    fun hx hy => mulWord_models W hp hp hx hy⟩
  · intro x y b
    rw [mulWord_layout H _ ht, mulWord_layout H _ ht]
  · intro b
    have hb : BusOK z i b.wk (fun _ => val z i b) := fun j => wk z i j b
    have h := (adder_law (2*W) hp).result P (b+mulSize P P W) hb
    have stop : val z i (b+mulSize P P W) = val z i b + mulWordN H H (val z i W) :=
      congrArg (val z i b + ·) hs
    rw [hp, add_size (2*W) hp, stop] at h
    rw [mulWord_layout H _ ht]
    exact h

def multiplier (W : E) : Merge := mulMerge (cover (2*W)) W

theorem multiplier_law (z i : Nat) (W : E) :
    (multiplier W).Law z i (mulB (val z i W)) (fun b => (mulB (val z i W) id id b).out) :=
  mulMerge_law W (cover_eq z i (2*W)) (Series.rounds_cover (2*val z i W))

#print axioms multiplier_law

end CCV.GridCursor
