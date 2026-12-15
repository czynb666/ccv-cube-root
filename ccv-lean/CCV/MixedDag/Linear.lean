import CCV.MixedDag.Defs

namespace CCV.MixedDag
open Sharing Series SeriesDag MixedSeries

variable {v : Trace} {ρ : Env} {b d W n r : Nat} {A : Matrix} {z : Bus} {a : Lines}
  {X : IMat} {u : IVec}

/-- Both products read the old matrices, so their depths are not added. -/
private theorem linearCell_spec {P S : Matrix} {Y : IMat} {i j : Nat} (hw : 0 < W)
    (hp : ZMat v ρ b d W n n P X) (hs : ZMat v ρ b d W n n S Y) (hi : i < n) (hj : j < n)
    (hpp : Signed W (imm n X X i j)) (hps : Signed W (imm n X Y i j))
    (ht : Signed W (Y i j * radix 0)) (hsum : Signed W (Y i j * radix 0 + imm n X Y i j)) :
    Spec v b (dblCellB W n 0 P S i j) (dblCellN W n) (fun q =>
      Z v ρ (b+dblCellN W n) (d+dblD W n) W q.1 (imm n X X i j) ∧
      Z v ρ (b+dblCellN W n) (d+dblD W n) W q.2 (Y i j * radix 0 + imm n X Y i j)) := by
  rw [dblCellB, dblCellN, dblD, ← Nat.add_assoc b, ← Nat.add_assoc (b+zdotN W n),
    ← Nat.add_assoc (b+zdotN W n+zdotN W n), ← Nat.add_assoc d, ← Nat.add_assoc d]
  refine Spec.seq (trees.dot (c := fun k => P k j) (y := fun k => X k j) hw
    (hp i hi) (fun k hk => hp k hk j hj) hpp) ?_
  intro pp hpp'
  have h1 := Nat.le_add_right b (zdotN W n)
  refine Spec.seq (trees.dot (c := fun k => S k j) (y := fun k => Y k j) hw
    (hp.mono h1 (Nat.le_refl d) i hi) (fun k hk => (hs k hk j hj).mono h1 (Nat.le_refl d)) hps) ?_
  intro ps hps'
  refine Spec.seq (alu.shl 0 hw ((hs i hi j hj).mono
    (Nat.le_trans h1 (Nat.le_add_right _ _)) (Nat.le_add_right d (zdotD W n))) ht) ?_
  intro t ht'
  refine matrixAlias_spec (alu.add hw ht'
    (hps'.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hsum) ?_
  exact fun _ hq => ⟨hpp'.mono (by omega) (by omega), hq⟩

private theorem linearStep_spec (hw : 0 < W) (h : LinFits W n X u) (hr : r < rounds n)
    {U : Matrix × Matrix}
    (hp : ZMat v ρ b d W n n U.1 (idbl 0 n X r).1)
    (hs : ZMat v ρ b d W n n U.2 (idbl 0 n X r).2) :
    let T := idbl 0 n X (r+1)
    Spec v b (dblStepB W n 0 U) (dblN W n) (fun V =>
      ZMat v ρ (b+dblN W n) (d+dblD W n) W n n V.1 T.1 ∧
      ZMat v ρ (b+dblN W n) (d+dblD W n) W n n V.2 T.2) := by
  intro T
  let c := dblCellN W n
  let R (i j : Nat) (q : Bus × Bus) :=
    Z v ρ (b+dblN W n) (d+dblD W n) W q.1 (T.1 i j) ∧
    Z v ρ (b+dblN W n) (d+dblD W n) W q.2 (T.2 i j)
  dsimp only [dblStepB, dblN]
  refine matrixAlias_spec (Spec.par (n := n*c) (k := n)
    (fun i row => ∀ j, j < n → R i j (row j)) ?_) ?_
  · intro i hi
    apply Spec.par (n := c) (k := n) (R i)
    intro j hj
    obtain ⟨hpp, hps, ht, hsum⟩ := h.products r hr i hi j hj
    have hb : b ≤ b+i*(n*c)+j*c := by omega
    apply (linearCell_spec hw (hp.mono hb (Nat.le_refl d)) (hs.mono hb (Nat.le_refl d))
      hi hj hpp.total hps.total ht hsum).map
    intro q hq
    have hend := Nat.le_trans (Mantissa.end_lane hj (b+i*(n*c)) c) (Mantissa.end_lane hi b (n*c))
    exact ⟨hq.1.mono hend (Nat.le_refl _), hq.2.mono hend (Nat.le_refl _)⟩
  · intro grid hg
    exact ⟨fun i hi j hj => (hg i hi j hj).1, fun i hi j hj => (hg i hi j hj).2⟩

/-- For an arbitrary integer matrix, the zero-shift circuit implements both halves of `idbl`. -/
theorem double_spec (hw : 0 < W) (h : LinFits W n X u)
    (hA : ZMat v ρ b d W n n A X) (hz : Z v ρ b d W z 0) (hr : r ≤ rounds n) :
    let T := idbl 0 n X r
    Spec v b (doubleB W n A z r) (doubleN W n r) (fun U =>
      ZMat v ρ (b+doubleN W n r) (d+doubleD W n r) W n n U.1 T.1 ∧
      ZMat v ρ (b+doubleN W n r) (d+doubleD W n r) W n n U.2 T.2) := by
  induction r with
  | zero =>
    simp only [doubleB, doubleN, doubleD, idbl, Nat.zero_mul, Nat.add_zero]
    refine matrixAlias_spec (alu.lit (ρ := ρ) (d := d) hw h.unit) ?_
    intro e he
    refine ⟨hA.mono (Nat.le_add_right _ _) (Nat.le_refl d), ?_⟩
    intro i _ j _
    dsimp only [mark]
    split
    · exact he
    · exact hz.mono (Nat.le_add_right _ _) (Nat.le_refl d)
  | succ r ih =>
    dsimp only [doubleN, doubleD]
    rw [doubleB, Nat.succ_mul r, Nat.succ_mul r, ← Nat.add_assoc W,
      ← Nat.add_assoc b, ← Nat.add_assoc d]
    refine Spec.seq (ih (Nat.le_of_lt hr)) ?_
    intro U hU
    exact linearStep_spec hw h hr (U := U) hU.1 hU.2

theorem lin_spec (hw : 0 < W) (h : LinFits W n X u)
    (hA : ZMat v ρ b d W n n A X) (hz : Z v ρ b d W z 0) (hu : ZVec v ρ b d W n a u) :
    Spec v b (linB W n A z a) (linN W n) (fun y =>
      ZVec v ρ (b+linN W n) (d+linD W n) W n y (solveLinear n X u)) := by
  rw [linB, linN, linD, ← Nat.add_assoc b, ← Nat.add_assoc d]
  refine Spec.seq (double_spec hw h hA hz (Nat.le_refl _)) ?_
  intro U hU
  apply parZ (u := solveLinear n X u)
  intro i hi
  have hb := Nat.le_add_right (b+doubleN W n (rounds n)) (i*zdotN W n)
  exact trees.dot hw (hU.2.mono hb (Nat.le_refl _) i hi)
    (hu.mono (Nat.le_trans (Nat.le_add_right _ _) hb) (Nat.le_add_right _ _)) (h.last i hi).total

#print axioms double_spec
#print axioms lin_spec

end CCV.MixedDag
