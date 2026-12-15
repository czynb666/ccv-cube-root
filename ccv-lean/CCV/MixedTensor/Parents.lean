import CCV.MixedTensor.Core

namespace CCV.MixedTensor

open CCV.Spin CCV.Slots.Mix

variable {k : Nat}

private theorem scaled_coord (r : Rat) (F : Mat (k+1) → Mat (k+1)) (c : Nat)
    (h : Lin (fun X => coord (F X) c)) : Lin (fun X => coord (scl r (F X)) c) := by
  constructor
  · intro X Y
    rw [coord_scl, h.add, Rat.mul_add, coord_scl, coord_scl]
  · intro t X
    rw [coord_scl, h.scl, coord_scl, ← Rat.mul_assoc, Rat.mul_comm r t, Rat.mul_assoc]

private theorem scalar_coord (f : Mat (k+1) → Rat) (hf : Lin f) (c : Nat) :
    Lin (fun X => coord (scalar (f X) : Mat (k+1)) c) := by
  constructor
  · intro X Y; rw [hf.add, ← add_scalar, coord_add]
  · intro t X; rw [hf.scl, ← scl_scalar, coord_scl]

-- Each fibre is summed, so the forward label map need not be injective.
private theorem relabel_coord (f : Fin (k+1) → Fin (k+1)) (c : Nat) :
    Lin (fun X => coord (relabel f X) c) := by
  constructor
  · intro X Y
    rw [← coord_add]
    apply congrArg (fun Z => coord Z c)
    refine Mat.ext rfl ?_
    intro j
    simp only [relabel, add, Four.plus, Four.push, ← Four.sum_add]
    apply congrArg Four.sum
    funext i
    unfold Four.spike
    split
    · rfl
    · exact (Rat.zero_add 0).symm
  · intro t X
    rw [← coord_scl]
    apply congrArg (fun Z => coord Z c)
    refine Mat.ext rfl ?_
    intro j
    simp only [relabel, scl, Four.scale, Four.push, ← Four.sum_mul]
    apply congrArg Four.sum
    funext i
    unfold Four.spike
    split
    · rfl
    · exact (Rat.mul_zero t).symm

theorem un_lin (hn : 3 ≤ k+1) (o : Lift.Mixed.Linear (k+1)) (c : Nat) :
    Lin (fun X => coord (un hn o X X) c) := by
  cases o with
  | dual =>
    apply scaled_coord (model hn).sigma.a hat c
    constructor
    · intro X Y
      have e : hat (add X Y) = add (hat X) (hat Y) := by
        refine Mat.ext rfl ?_; intro i; simp only [hat, add, Four.plus]; grind
      rw [e, coord_add]
    · intro t X; rw [Spin.Mixed.hat_scl, coord_scl]
  | perm f => exact relabel_coord f c
  | ellP i => exact scalar_coord (ellP i) ⟨ellP_add i, ellP_scl i⟩ c
  | scaledQ i =>
    exact scaled_coord (inv (model hn).sigma).a (fun X => scalar (ellQ i X)) c
      (scalar_coord (ellQ i) ⟨ellQ_add i, ellQ_scl i⟩ c)

private theorem column_lin (S : Mat (k+1)) (c : Nat) :
    Lin (fun X : Mat (k+1) => coord (scl X.a S) c) := by
  simp only [coord_scl]
  exact ⟨fun X Y => Rat.add_mul X.a Y.a _, fun t X => Rat.mul_assoc t X.a _⟩

private theorem bin_parts (hn : 3 ≤ k+1) (o : Lift.Mixed.Binary (k+1)) (c : Nat) :
    ∃ l r : Mat (k+1) → Rat, Lin l ∧ Lin r ∧ ∀ X Y, coord (bin hn o X Y) c = l X + r Y := by
  have idlin : Lin (fun X : Mat (k+1) => coord X c) :=
    ⟨fun X Y => coord_add X Y c, fun t X => coord_scl t X c⟩
  cases o with
  | seed t =>
    let S := (model hn).proj t
    exact ⟨_, _, column_lin S c, column_lin ((model hn).compl S) c, fun X Y => coord_add _ _ c⟩
  | add => exact ⟨_, _, idlin, idlin, fun X Y => coord_add X Y c⟩
  | pack i j => exact ⟨_, _, column_lin (P i) c, column_lin (P j) c, fun X Y => coord_add _ _ c⟩
  | addLc f => exact ⟨_, _, idlin, column_lin ((model hn).lc f) c, fun X Y => coord_add _ _ c⟩

private theorem lin_zero {f : Mat (k+1) → Rat} (h : Lin f) : f (scalar 0) = 0 := by
  have e := h.scl 0 (scalar 0)
  rwa [scl_scalar, Rat.zero_mul, Rat.zero_mul] at e

theorem bin_left (hn : 3 ≤ k+1) (o : Lift.Mixed.Binary (k+1)) (c : Nat) :
    Lin (fun X => coord (bin hn o X (scalar 0)) c) := by
  obtain ⟨l, r, hl, hr, h⟩ := bin_parts hn o c
  simpa only [h, lin_zero hr, Rat.add_zero] using hl

theorem bin_right (hn : 3 ≤ k+1) (o : Lift.Mixed.Binary (k+1)) (c : Nat) :
    Lin (fun Y => coord (bin hn o (scalar 0) Y) c) := by
  obtain ⟨l, r, hl, hr, h⟩ := bin_parts hn o c
  simpa only [h, lin_zero hl, Rat.zero_add] using hr

theorem bin_split (hn : 3 ≤ k+1) (o : Lift.Mixed.Binary (k+1)) (c : Nat) (X Y : Mat (k+1)) :
    coord (bin hn o X Y) c =
      coord (bin hn o X (scalar 0)) c + coord (bin hn o (scalar 0) Y) c := by
  obtain ⟨l, r, hl, hr, h⟩ := bin_parts hn o c
  rw [h, h, h, lin_zero hl, lin_zero hr, Rat.add_zero, Rat.zero_add]

#print axioms un_lin
#print axioms bin_left
#print axioms bin_right
#print axioms bin_split

end CCV.MixedTensor
