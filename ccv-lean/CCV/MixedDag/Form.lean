import CCV.MixedDag.Defs

namespace CCV.MixedDag
open Sharing Series SeriesDag MixedSeries

variable {v : Trace} {ρ : Env} {b d W m n i j k : Nat}
  {p : System Bus} {F : System Int} {z : Bus} {a : Lines} {x : IVec}

private theorem coeff_spec (hw : 0 < W) (hp : ZSystem v ρ b d W n p F)
    (hz : Z v ρ b d W z 0) (hi : i < n) (hj : j < n) (hk : k < n)
    (hs : Signed W (directed m F i j k)) :
    Spec v b (coeffB W m p z i j k) (addN (rounds W) W) (fun r =>
      Z v ρ (b+addN (rounds W) W) (d+addD (rounds W)) W r (directed m F i j k)) := by
  unfold coeffB
  unfold directed at hs ⊢
  refine SeriesDag.alu.add hw ?_ ?_ hs
  · split
    · exact hp.Q i hi j hj k hk
    · exact hz
  · split
    · exact hp.Q i hi k hk j hj
    · exact hz

private theorem formCell_spec (hw : 0 < W) (h : FormFits W m n F x)
    (hp : ZSystem v ρ b d W n p F) (hz : Z v ρ b d W z 0)
    (ha : ZVec v ρ b d W n a x) (hi : i < n) (hj : j < n) :
    Spec v b (formCellB W m n p z a i j) (formCellN W n) (fun r =>
      Z v ρ (b+formCellN W n) (d+formD W n) W r (matrix m n F x i j)) := by
  rw [formCellB, formCellN, formD, ← Nat.add_assoc b, ← Nat.add_assoc (b+n*addN (rounds W) W),
    ← Nat.add_assoc d, ← Nat.add_assoc d]
  refine Spec.seq (parZ (ρ := ρ) (W := W) (d := d+addD (rounds W)) (u := directed m F i j) ?_) ?_
  · intro k hk
    have hb := Nat.le_add_right b (k * addN (rounds W) W)
    exact coeff_spec hw (hp.mono hb (Nat.le_refl d)) (hz.mono hb (Nat.le_refl d))
      hi hj hk (h.coeff i hi j hj k hk)
  · intro c hc
    refine Spec.seq (SeriesDag.trees.dot hw hc
      (ha.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (h.terms i hi j hj).total) ?_
    intro t ht
    exact SeriesDag.alu.add hw ((hp.A i hi j hj).mono (by omega) (by omega)) ht (h.entry i hi j hj)

/-- All cells read the same input system and vector, so their depths do not accumulate. -/
theorem form_spec (hw : 0 < W) (h : FormFits W m n F x) (hp : ZSystem v ρ b d W n p F)
    (hz : Z v ρ b d W z 0) (ha : ZVec v ρ b d W n a x) :
    Spec v b (formB W m n p z a) (formN W n) (fun A =>
      ZMat v ρ (b+formN W n) (d+formD W n) W n n A (matrix m n F x)) := by
  let s := formCellN W n
  let R (i j : Nat) (r : Bus) := Z v ρ (b+formN W n) (d+formD W n) W r (matrix m n F x i j)
  unfold formB formN
  apply Spec.par (fun i (row : Lines) => ∀ j, j < n → R i j (row j))
  intro i hi
  apply Spec.par (R i)
  intro j hj
  have hb : b ≤ b+i*(n*s)+j*s := by omega
  apply (formCell_spec hw h (hp.mono hb (Nat.le_refl d)) (hz.mono hb (Nat.le_refl d))
    (ha.mono hb (Nat.le_refl d)) hi hj).map
  intro r hr
  exact hr.mono (Nat.le_trans (Mantissa.end_lane hj (b+i*(n*s)) s)
    (Mantissa.end_lane hi b (n*s))) (Nat.le_refl _)

#print axioms form_spec

end CCV.MixedDag
