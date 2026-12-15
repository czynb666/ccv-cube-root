import CCV.MixedTail.Defs

namespace CCV.MixedTail
open Sharing SeriesDag MixedSeries MixedDag MixedClear

variable {v : Trace} {ρ : Env} {s d W n p R : Nat} {x y g : Bus} {a : Fraction}

theorem grid_spec (hx : Z v ρ s d W x a.num) (hy : U v ρ s d W y a.den)
    (hg : U v ρ s d W g n) (ha : 0 < a.den) :
    Spec v s (gridTwosB W x y g) (gridTwosN W) (fun r =>
      Z v ρ (s+gridTwosN W) (d+gridTwosD W) (2*W+1) r (nearest n a)) := by
  obtain ⟨f,hf,ex⟩ := hx
  obtain ⟨b,hb,ey⟩ := hy
  obtain ⟨u,hu,eg⟩ := hg
  apply (gridTwosB_spec hf hb hu).map
  intro r hr
  refine ⟨_,hr,?_⟩
  have hpos : 0 < Words.val ρ W b := ey.symm ▸ ha
  rw [Words.Bits.gridTwos_val ρ f u hpos, ex, ey, eg, nearest]

/-- The wire just above the grid bit doubles as a shared zero source. -/
theorem unit_spec (hp : p+1 < W) :
    Spec v s (unitB W p) (unitN W) (fun g =>
      U v ρ (s+unitN W) (d+unitD) W g (2^p) ∧
      Bit v ρ (s+unitN W) (d+unitD) (g (p+1)) (.lit false)) := by
  apply (unitB_spec (ρ := ρ) (d := d) W p).map
  intro g hg
  refine ⟨⟨_,hg,?_⟩,?_⟩
  · rw [Words.Wire.unit_val, ite_eq_left (Nat.lt_trans (Nat.lt_succ_self _) hp)]
  · simpa [Words.Wire.unitAt] using hg (p+1) hp

/-- The same aliases work for low-bit truncation and sign extension. -/
def gridPorts (W : Nat) (z : Lines) : Lines := fun i => signWire (2*W+1) 0 (z i)

theorem gridPorts_spec {z : Lines} {t : Series.IVec}
    (hz : ZVec v ρ s d (2*W+1) n z t) (hR : 0 < R)
    (hfit : ∀ i, i < n → Series.Signed R (t i)) :
    ZVec v ρ s d R n (gridPorts W z) t := by
  intro i hi
  have h := widen_spec (hz i hi) (Nat.succ_pos _) (Nat.le_max_left _ R)
  exact h.narrow hR (Nat.le_max_right _ _) (hfit i hi)

#print axioms grid_spec
#print axioms unit_spec
#print axioms gridPorts_spec

end CCV.MixedTail
