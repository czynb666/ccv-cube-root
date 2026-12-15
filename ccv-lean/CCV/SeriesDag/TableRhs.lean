import CCV.SeriesDag.TableDefs

namespace CCV.SeriesDag.Table
open Sharing Series

variable {v : Trace} {ρ : Env} {b d B m n i a : Nat} {p : Pins} {g : Nat → Row}
  {w : IVec} {C : Matrix} {z pos neg : Bus}

theorem conv_spec (trees : Trees) (ho : NoOverflow B m g w) (hn : n < B)
    (hc : ZMat v ρ b d (width B m) m (n+1) C (itable B m g w n))
    (hz : Z v ρ b d (width B m) z 0) (hi : i < m) (ha : a < m) :
    let W := width B m
    Spec v b (zdotB W B (fun l => if l < n then C a (l+1) else z) (fun l => C i (n-l)))
      (zdotN W B) (fun r => Z v ρ (b+zdotN W B) (d+zdotD W B) W r
        (isum n (iconv (itable B m g w n) a i n))) := by
  dsimp only
  rw [← pad_conv _ _ _ (Nat.le_of_lt hn)]
  refine trees.dot (x := fun l => if l < n then itable B m g w n a (l+1) else 0)
    (y := fun l => itable B m g w n i (n-l)) (width_pos B m) ?_ ?_ ?_
  · intro l _
    split
    · exact hc a ha _ (by omega)
    · exact hz
  · exact fun _ _ => hc i hi _ (Nat.lt_succ_of_le (Nat.sub_le _ _))
  · rw [pad_conv _ _ _ (Nat.le_of_lt hn)]
    exact (ho.convolution n hn i hi a ha).total

theorem masked_spec (alu : Alu) (trees : Trees) (ho : NoOverflow B m g w) (hn : n < B)
    (hp : Knows v ρ b d m p g)
    (hc : ZMat v ρ b d (width B m) m (n+1) C (itable B m g w n))
    (hz : Z v ρ b d (width B m) z 0) (hi : i < m) (ha : a < m) :
    let W := width B m
    Spec v b (maskedB B m n i p C z a) (maskedN W B)
      (fun r => Z v ρ (b+maskedN W B) (d+maskedD W B) W r
        (invTerms (g i) (itable B m g w n) i n a)) := by
  dsimp only [maskedB, maskedN, maskedD]
  rw [← Nat.add_assoc b, ← Nat.add_assoc d]
  refine Spec.seq (conv_spec trees ho hn hc hz hi ha) ?_
  intro u hu
  exact alu.choose ((hp.inv i hi a ha).mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hu
    (hz.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem inv_spec (alu : Alu) (trees : Trees) (ht : Topo m g) (ho : NoOverflow B m g w)
    (hn : n < B) (hp : Knows v ρ b d m p g)
    (hc : ZMat v ρ b d (width B m) m (n+1) C (itable B m g w n))
    (hz : Z v ρ b d (width B m) z 0) (hi : i < m) :
    let W := width B m
    Spec v b (invB B m n i p C z) (invN W B m)
      (fun r => Z v ρ (b+invN W B m) (d+invD W B m) W r
        (0 - isum m (invTerms (g i) (itable B m g w n) i n))) := by
  dsimp only [invB, invN, invD]
  rw [← Nat.add_assoc b, ← Nat.add_assoc (b+_), ← Nat.add_assoc d, ← Nat.add_assoc d]
  have hf := inv_fits ht ho hn hi
  refine Spec.seq (parZ (ρ := ρ) (d := d+maskedD (width B m) B) (W := width B m)
    (u := invTerms (g i) (itable B m g w n) i n) ?_) ?_
  · intro a ha
    exact masked_spec alu trees ho hn (hp.mono (Nat.le_add_right _ _) (Nat.le_refl _))
      (hc.mono (Nat.le_add_right _ _) (Nat.le_refl _))
      (hz.mono (Nat.le_add_right _ _) (Nat.le_refl _)) hi ha
  · intro u hu
    refine Spec.seq (trees.sum (width_pos B m) hu hf.1) ?_
    intro s hs
    exact alu.sub (width_pos B m) (hz.mono (by omega) (by omega)) hs hf.2

theorem row_spec (alu : Alu) (trees : Trees) (ht : Topo m g) (ho : NoOverflow B m g w)
    (hn : n < B) (hp : Knows v ρ b d m p g)
    (hc : ZMat v ρ b d (width B m) m (n+1) C (itable B m g w n))
    (hz : Z v ρ b d (width B m) z 0) (hpos : Z v ρ b d (width B m) pos (plusVal B m n))
    (hneg : Z v ρ b d (width B m) neg (minusVal B m n)) (hi : i < m) :
    let W := width B m
    Spec v b (rowB B m n p C z pos neg i) (rowN W B m)
      (fun r => Z v ρ (b+rowN W B m) (d+rowD W B m) W r (irhs B m g (itable B m g w n) n i)) := by
  dsimp only [rowB, rowN, rowD]
  rw [← Nat.add_assoc b, ← Nat.add_assoc (b+_), ← Nat.add_assoc d, ← Nat.add_assoc d,
    ← rhs_eq _ _ _ ht hi]
  refine Spec.seq (inv_spec alu trees ht ho hn hp hc hz hi) ?_
  intro u hu
  refine Spec.seq (alu.choose ((hp.minus i hi).mono (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    (hneg.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hu) ?_
  intro s hs
  exact alu.choose ((hp.plus i hi).mono (by omega) (by omega)) (hpos.mono (by omega) (by omega)) hs

theorem rhs_spec (alu : Alu) (trees : Trees) (ht : Topo m g) (ho : NoOverflow B m g w)
    (hn : n < B) (hp : Knows v ρ b d m p g)
    (hc : ZMat v ρ b d (width B m) m (n+1) C (itable B m g w n)) :
    let W := width B m
    Spec v b (rhsB B m n p C) (rhsN W B m) (fun r => ∀ i, i < m →
      Z v ρ (b+rhsN W B m) (d+rowD W B m) W (r i) (irhs B m g (itable B m g w n) n i)) := by
  dsimp only [rhsB, rhsN]
  rw [← Nat.add_assoc b, ← Nat.add_assoc (b+_), ← Nat.add_assoc (b+_+_)]
  refine Spec.seq (alu.lit (ρ := ρ) (d := d) (width_pos B m) (signed_zero _)) ?_
  intro z hz
  refine Spec.seq (alu.lit (ρ := ρ) (d := d) (width_pos B m) (plus_fit m hn)) ?_
  intro pos hpos
  refine Spec.seq (alu.lit (ρ := ρ) (d := d) (width_pos B m) (minus_fit m hn)) ?_
  intro neg hneg
  apply parZ
  intro i hi
  exact row_spec alu trees ht ho hn (hp.mono (by omega) (Nat.le_refl _))
    (hc.mono (by omega) (Nat.le_refl _)) (hz.mono (by omega) (Nat.le_refl _))
    (hpos.mono (by omega) (Nat.le_refl _)) (hneg.mono (Nat.le_add_right _ _) (Nat.le_refl _)) hi

#print axioms conv_spec
#print axioms inv_spec
#print axioms rhs_spec

end CCV.SeriesDag.Table
