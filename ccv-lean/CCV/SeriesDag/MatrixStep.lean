import CCV.SeriesDag.MatrixDefs

namespace CCV.SeriesDag
open Sharing Series

variable {v : Trace} {ρ : Env} {b d W B m i j k r : Nat} {P S : Matrix} {X Y : IMat}

/-- Rearranging the output addresses does not allocate any gates. -/
theorem matrixAlias_spec {α β : Type} {f : Build α} {g : α → β} {n : Nat}
    {A : α → Prop} {C : β → Prop} (hf : Spec v b f n A) (hg : ∀ a, A a → C (g a)) :
    Spec v b (seqB f (fun a => pureB (g a))) n C :=
  Spec.seq (m := 0) hf (fun a ha => Spec.pure (hg a ha))

private theorem dblCell_spec (alu : Alu) (trees : Trees) (hw : 0 < W)
    (hp : ZMat v ρ b d W m m P X) (hs : ZMat v ρ b d W m m S Y) (hi : i < m) (hj : j < m)
    (hpp : Signed W (imm m X X i j)) (hps : Signed W (imm m X Y i j))
    (ht : Signed W (Y i j * radix k)) (hu : Signed W (Y i j * radix k + imm m X Y i j)) :
    Spec v b (dblCellB W m k P S i j) (dblCellN W m) (fun a =>
      Z v ρ (b+dblCellN W m) (d+dblD W m) W a.1 (imm m X X i j) ∧
      Z v ρ (b+dblCellN W m) (d+dblD W m) W a.2 (Y i j * radix k + imm m X Y i j)) := by
  rw [dblCellB, dblCellN, dblD, ← Nat.add_assoc b, ← Nat.add_assoc (b+zdotN W m),
    ← Nat.add_assoc (b+zdotN W m+zdotN W m), ← Nat.add_assoc d, ← Nat.add_assoc d]
  refine Spec.seq (trees.dot (c := fun l => P l j) (y := fun l => X l j) hw
    (hp i hi) (fun l hl => hp l hl j hj) hpp) ?_
  intro pp hpp'
  have h1 := Nat.le_add_right b (zdotN W m)
  refine Spec.seq (trees.dot (c := fun l => S l j) (y := fun l => Y l j) hw
    (hp.mono h1 (Nat.le_refl d) i hi) (fun l hl => (hs l hl j hj).mono h1 (Nat.le_refl d)) hps) ?_
  intro ps hps'
  refine Spec.seq (alu.shl k hw ((hs i hi j hj).mono
    (Nat.le_trans h1 (Nat.le_add_right _ _)) (Nat.le_add_right d (zdotD W m))) ht) ?_
  intro t ht'
  refine Spec.seq (m := 0) (alu.add hw ht'
    (hps'.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hu) ?_
  intro u hu'
  apply Spec.pure
  exact ⟨hpp'.mono (by omega) (by omega), hu'⟩

/-- The two grids have the same lane layout and use only the preceding level. -/
theorem dblStep_spec (alu : Alu) (trees : Trees) {g : Nat → Row} {w : IVec}
    (ho : NoOverflow B m g w) (hr : r < rounds m) {U : Matrix × Matrix}
    (hp : ZMat v ρ b d (width B m) m m U.1 (idbl B m (imat B g w) r).1)
    (hs : ZMat v ρ b d (width B m) m m U.2 (idbl B m (imat B g w) r).2) :
    let W := width B m
    let T := idbl B m (imat B g w) (r+1)
    Spec v b (dblStepB W m (2^r*B) U) (dblN W m) (fun A =>
      ZMat v ρ (b+dblN W m) (d+dblD W m) W m m A.1 T.1 ∧
      ZMat v ρ (b+dblN W m) (d+dblD W m) W m m A.2 T.2) := by
  intro W T
  let n := dblCellN W m
  let R (i j : Nat) (a : Bus × Bus) :=
    Z v ρ (b+dblN W m) (d+dblD W m) W a.1 (T.1 i j) ∧
    Z v ρ (b+dblN W m) (d+dblD W m) W a.2 (T.2 i j)
  dsimp only [dblStepB, dblN]
  refine matrixAlias_spec (Spec.par (n := m*n) (k := m)
    (fun i a => ∀ j, j < m → R i j (a j)) ?_) ?_
  · intro i hi
    apply Spec.par (n := n) (k := m) (R i)
    intro j hj
    obtain ⟨hpp,hps,ht,hu⟩ := ho.products r hr i hi j hj
    have hb : b ≤ b+i*(m*n)+j*n := by omega
    apply (dblCell_spec alu trees (width_pos B m) (hp.mono hb (Nat.le_refl d))
      (hs.mono hb (Nat.le_refl d)) hi hj hpp.total hps.total ht hu).map
    intro a ha
    have hend := Nat.le_trans (Mantissa.end_lane hj (b+i*(m*n)) n) (Mantissa.end_lane hi b (m*n))
    exact ⟨ha.1.mono hend (Nat.le_refl _), ha.2.mono hend (Nat.le_refl _)⟩
  · intro a ha
    exact ⟨fun i hi j hj => (ha i hi j hj).1, fun i hi j hj => (ha i hi j hj).2⟩

#print axioms dblStep_spec

end CCV.SeriesDag
