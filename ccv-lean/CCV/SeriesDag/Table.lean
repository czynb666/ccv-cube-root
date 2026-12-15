import CCV.SeriesDag.TableRhs

namespace CCV.SeriesDag
open Sharing Series

variable {v : Trace} {ρ : Env} {b d B m n : Nat} {p : Pins} {g : Nat → Row} {w : IVec}
  {S C : Matrix} {r : Nat → Bus}

namespace Table

theorem dots_spec (trees : Trees) (ho : NoOverflow B m g w) (hn : n < B)
    (hs : ZMat v ρ b d (width B m) m m S (igeom B m g w))
    (hr : ∀ j, j < m → Z v ρ b d (width B m) (r j) (irhs B m g (itable B m g w n) n j)) :
    let W := width B m
    Spec v b (parB m (zdotN W m) (fun i => zdotB W m (S i) r)) (m * zdotN W m)
      (fun y => ∀ i, i < m → Z v ρ (b+m*zdotN W m) (d+zdotD W m) W (y i)
        (isum m (idot B m g (igeom B m g w) (itable B m g w n) n i))) := by
  apply parZ (u := fun i => isum m (idot B m g (igeom B m g w) (itable B m g w n) n i))
  intro i hi
  exact trees.dot (x := igeom B m g w i) (y := irhs B m g (itable B m g w n) n) (width_pos B m)
    (fun j hj => (hs i hi j hj).mono (Nat.le_add_right _ _) (Nat.le_refl d))
    (fun j hj => (hr j hj).mono (Nat.le_add_right _ _) (Nat.le_refl d)) (ho.dots n hn i hi).total

theorem step_spec (alu : Alu) (trees : Trees) (ht : Topo m g) (ho : NoOverflow B m g w)
    (hn : n < B) (hp : Knows v ρ b d m p g)
    (hs : ZMat v ρ b d (width B m) m m S (igeom B m g w))
    (hc : ZMat v ρ b d (width B m) m (n+1) C (itable B m g w n)) :
    Spec v b (stepB B m n p S C) (stepN B m) (fun A =>
      ZMat v ρ (b+stepN B m) (d+stepD B m) (width B m) m (n+1+1) A (itable B m g w (n+1))) := by
  dsimp only [stepB, stepN, stepD]
  rw [← Nat.add_assoc b, ← Nat.add_assoc d]
  refine Spec.seq (rhs_spec alu trees ht ho hn hp hc) ?_
  intro r hr
  refine Spec.seq (m := 0) (dots_spec trees ho hn
    (hs.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hr) ?_
  intro y hy
  apply Spec.pure
  intro i hi k hk
  simp only [itable, ifill]
  split
  · exact alu.shr (2^rounds m*B) (width_pos B m) (hy i hi)
  · exact (hc i hi k (by omega)).mono (by omega) (by omega)

/-- Only the prefix through order `n` is needed for the next step. -/
theorem fill_spec (alu : Alu) (trees : Trees) (ht : Topo m g) (ho : NoOverflow B m g w)
    (hp : Knows v ρ b d m p g) (hs : ZMat v ρ b d (width B m) m m S (igeom B m g w))
    (hn : n ≤ B) :
    Spec v b (fillB B m p S n) (width B m + n * stepN B m) (fun C =>
      ZMat v ρ (b+(width B m + n * stepN B m)) (d+n*stepD B m) (width B m) m (n+1) C
        (itable B m g w n)) := by
  induction n with
  | zero =>
    simp only [fillB, Nat.zero_mul, Nat.add_zero]
    refine Spec.seq (m := 0) (alu.lit (ρ := ρ) (d := d) (width_pos B m) (one_fit B m)) ?_
    intro one hone
    apply Spec.pure
    intro i _ k hk
    have he : k = 0 := by omega
    subst k
    exact hone
  | succ n ih =>
    rw [fillB, Nat.succ_mul n, Nat.succ_mul n, ← Nat.add_assoc (width B m),
      ← Nat.add_assoc b, ← Nat.add_assoc d]
    refine Spec.seq (ih (Nat.le_of_lt hn)) ?_
    exact fun _ hc => step_spec alu trees ht ho hn
      (hp.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (hs.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hc

end Table

theorem table_spec (alu : Alu) (trees : Trees) (ht : Topo m g) (ho : NoOverflow B m g w)
    (hp : Knows v ρ b d m p g) (hs : ZMat v ρ b d (width B m) m m S (igeom B m g w)) :
    Spec v b (tableB B m p S) (tableN B m) (fun C =>
      ZMat v ρ (b+tableN B m) (d+tableD B m) (width B m) m (B+1) C (itable B m g w B)) :=
  Table.fill_spec alu trees ht ho hp hs (Nat.le_refl B)

#print axioms Table.dots_spec
#print axioms Table.step_spec
#print axioms Table.fill_spec
#print axioms table_spec

end CCV.SeriesDag
