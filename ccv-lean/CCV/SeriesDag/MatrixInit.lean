import CCV.SeriesDag.MatrixDefs

namespace CCV.SeriesDag
open Sharing Series

variable {v : Trace} {ρ : Env} {b d W B m i j : Nat} {g : Nat → Row} {w : IVec}
  {p : Pins} {q : Mantissa.Lines} {zero unit neg x y : Bus}

private theorem imat_pick_eq (B : Nat) (g : Nat → Row) (w : IVec) (i j : Nat) :
    (if isRhs (g i) j then (if isLhs (g i) j then radix B else radix B - w i)
     else if isLhs (g i) j then w i else if isInv (g i) j then -radix B else 0) =
      imat B g w i j := by
  unfold imat
  cases g i with
  | plus | minus => rfl
  | inv a => by_cases h : a = j <;> simp [isRhs, isLhs, isInv, mark, h]
  | avg a c =>
    by_cases h : a = j <;> by_cases k : c = j <;>
      simp [isRhs, isLhs, isInv, mark, h, k] <;> omega

private theorem imatPick_spec (alu : Alu) (hp : Knows v ρ b d m p g) (hi : i < m) (hj : j < m)
    (hz : Z v ρ b d W zero 0) (hu : Z v ρ b d W unit (radix B))
    (hn : Z v ρ b d W neg (-radix B)) (hx : Z v ρ b d W x (w i))
    (hy : Z v ρ b d W y (radix B - w i)) :
    Spec v b (imatPickB W p i j zero unit neg x y) (imatPickN W)
      (fun a => Z v ρ (b+imatPickN W) (d+imatPickD) W a (imat B g w i j)) := by
  rw [imatPickB, imatPickN, ← Nat.add_assoc b, ← Nat.add_assoc (b+chooseN W),
    ← Nat.add_assoc (b+chooseN W+chooseN W), imatPickD, ← Nat.add_assoc d, ← Nat.add_assoc d,
    ← imat_pick_eq B g w i j]
  refine Spec.seq (alu.choose (hp.inv i hi j hj) hn hz) ?_
  intro other ho
  have hl := hp.lhs i hi j hj
  have h1 := Nat.le_add_right b (chooseN W)
  refine Spec.seq (alu.choose (hl.mono h1 (Nat.le_refl d))
    (hu.mono h1 (Nat.le_refl d)) (hy.mono h1 (Nat.le_refl d))) ?_
  intro withRight hr
  have h2 := Nat.le_trans h1 (Nat.le_add_right _ (chooseN W))
  have hd := Nat.le_add_right d chooseD
  refine Spec.seq (alu.choose (hl.mono h2 hd) (hx.mono h2 hd)
    (ho.mono (Nat.le_add_right _ _) (Nat.le_refl _))) ?_
  intro noRight hl'
  exact alu.choose ((hp.rhs i hi j hj).mono (by omega) (by omega))
    (hr.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hl'

private theorem imatRow_spec (alu : Alu) (hw : B < W-1)
    (hp : Knows v ρ b d m p g) (hi : i < m) (hq : Mantissa.Code v ρ b d B (q i) (w i))
    (hz : Z v ρ b d W zero 0) (hu : Z v ρ b d W unit (radix B))
    (hn : Z v ρ b d W neg (-radix B)) :
    Spec v b (imatRowB W B m p q zero unit neg i) (imatRowN W m)
      (fun a => ∀ j, j < m → Z v ρ (b+imatRowN W m) (d+imatD W) W (a j) (imat B g w i j)) := by
  have hf : Signed W (radix B - w i) := by
    obtain ⟨n,h,e⟩ := hq
    have := h.fit
    have : 2^B < 2^(W-1) := Nat.pow_lt_pow_right (by decide) hw
    unfold Signed radix
    omega
  rw [imatRowB, imatRowN, imatD, ← Nat.add_assoc b, ← Nat.add_assoc (b+lowN W),
    ← Nat.add_assoc d, ← Nat.add_assoc d]
  refine Spec.seq (alu.extend (show B < W by omega) hq) ?_
  intro a ha
  refine Spec.seq (alu.sub (by omega) (hu.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) ha hf) ?_
  intro c hc
  apply parZ (u := imat B g w i)
  intro j hj
  have hb : b ≤ b+lowN W+subN (rounds W) W+j*imatPickN W := by omega
  have hd : d ≤ d+lowD+subD (rounds W) := by omega
  exact imatPick_spec (w := w) alu (hp.mono hb hd) hi hj (hz.mono hb hd) (hu.mono hb hd)
    (hn.mono hb hd) (ha.mono (by omega) (Nat.le_add_right _ _))
    (hc.mono (Nat.le_add_right _ _) (Nat.le_refl _))

theorem imat_spec (alu : Alu) (hp : Knows v ρ b d m p g) (hq : Mantissa.Codes v ρ b d B m q w) :
    let W := width B m
    Spec v b (imatB B m p q) (imatN W m) (fun U =>
      ZMat v ρ (b+imatN W m) (d+imatD W) W m m U.1 (imat B g w) ∧
      ZMat v ρ (b+imatN W m) (d+imatD W) W m m U.2 (mark (radix B))) := by
  intro W
  have hw : B < W-1 := by unfold W width expo; omega
  have hr : Signed W (radix B) ∧ Signed W (-radix B) := by
    have hp := Nat.two_pow_pos B
    have : 2^B < 2^(W-1) := Nat.pow_lt_pow_right (by decide) hw
    unfold Signed radix
    omega
  rw [imatB, imatN, ← Nat.add_assoc b, ← Nat.add_assoc (b+W), ← Nat.add_assoc (b+W+W)]
  have hw' : 0 < W := width_pos B m
  refine Spec.seq (alu.lit (ρ := ρ) (d := d) hw' (signed_zero W)) ?_
  intro z hz
  refine Spec.seq (alu.lit (ρ := ρ) (d := d) hw' hr.1) ?_
  intro u hu
  refine Spec.seq (alu.lit (ρ := ρ) (d := d) hw' hr.2) ?_
  intro a ha
  refine Spec.seq (m := 0) (Spec.par (fun i r => ∀ j, j < m →
    Z v ρ (b+W+W+W+m*imatRowN W m) (d+imatD W) W (r j) (imat B g w i j)) ?_) ?_
  · intro i hi
    have hb : b ≤ b+W+W+W+i*imatRowN W m := by omega
    apply (imatRow_spec (w := w) (q := q) alu hw (hp.mono hb (Nat.le_refl d)) hi
      ((hq i hi).mono hb (Nat.le_refl d)) (hz.mono (by omega) (Nat.le_refl d))
      (hu.mono (by omega) (Nat.le_refl d)) (ha.mono (Nat.le_add_right _ _) (Nat.le_refl d))).map
    exact fun _ h j hj => (h j hj).mono (Mantissa.end_lane hi _ _) (Nat.le_refl _)
  · intro A hA
    apply Spec.pure
    refine ⟨hA, ?_⟩
    intro i _ j _
    dsimp only [mark]
    split
    · exact hu.mono (by omega) (Nat.le_add_right _ _)
    · exact hz.mono (by omega) (Nat.le_add_right _ _)

#print axioms imat_spec

end CCV.SeriesDag
