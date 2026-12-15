import CCV.Ball.Layout
import CCV.Ball.Readout

namespace CCV.Ball

variable {V W : Type} [Space V] [Space W] {L : Nat}
    {X T : V → V} {A s : W → W} {C : Nat → W → W}

/-- Vector projection of a slot array, without any action of a coefficient map. -/
def Layout.prefix (g : Layout L V W) (u : V) : Nat → W
  | 0 => smulV 0 (g.read 0 u)
  | m+1 => addV (g.prefix u m) (smulV ((1/4 : Rat)^m) (g.read m u))

def Layout.project (g : Layout L V W) (u : V) : W :=
  addV (g.prefix u (L+1)) (smulV ((1/4 : Rat)^L) (g.star u))

theorem Layout.project_test (g : Layout L V W) (z : W) (u : V) :
    ip z (g.project u) = ordinaryProj (L+1) (fun k => ip z (g.read k u)) +
      (1/4 : Rat)^L * ip z (g.star u) := by
  have hh (m : Nat) : ip z (g.prefix u m) = ordinaryProj m (fun k => ip z (g.read k u)) := by
    induction m with
    | zero => rw [Layout.prefix, ordinaryProj, ip_smul_right, Rat.zero_mul]
    | succ m ih => rw [Layout.prefix, ordinaryProj, ip_add_right, ip_smul_right, ih]
  rw [Layout.project, ip_add_right, ip_smul_right, hh]

/-- Test vectors paired against a coordinate are dual to its inclusion. The
    only off-diagonal input needed is column zero. No facts about T occur here. -/
structure Probes (g : Layout L V W) where
  slot : Nat → W → V
  star : W → V
  pair (k) : k ≤ L → ∀ z u, ip (slot k z) u = ip z (g.read k u)
  last (z u) : ip (star z) u = ip z (g.star u)
  same (k) : k ≤ L → ∀ z, g.read k (slot k z) = z
  sameStar (z) : g.star (star z) = z
  other (k) : 0 < k → k ≤ L → ∀ z v, ip v (g.read k (slot 0 z)) = 0
  otherStar (z v) : ip v (g.star (slot 0 z)) = 0
  zeroProj (z) : g.project (slot 0 z) = z

/-- It suffices for the external vector action to furnish two columns and
    intertwine the vector projection. No scalar tail equation is required. -/
def Probes.toSlotTests {g : Layout L V W} (p : Probes g) (ha : SA A) (hx : g.Diagonal X A)
    (hcol : ∀ k, k ≤ L → ∀ z, g.read k (T (p.slot 0 z)) = smulV ((1/2 : Rat)^k) (C k z))
    (hend : ∀ z, g.star (T (p.star z)) = s z)
    (hπ : ∀ u, g.project (T u) = s (g.project u)) : SlotTests L X T A C s where
  slot := p.slot
  star := p.star
  diag k hk z := by rw [q, p.pair k hk, hx.1 k hk, p.same k hk, q]
  diagStar z := by rw [q, p.last, hx.2, p.sameStar, q]
  orth k hk hkL z := by rw [p.pair k hkL, hx.1 k hkL, ha, p.other k hk hkL]
  orthStar z := by rw [p.last, hx.2, ha, p.otherStar]
  endpoint z := by rw [q, p.last, hend, q]
  column k hk z := by rw [p.pair k hk, hcol k hk, ip_smul_right, q]
  project z := by
    have h (m : Nat) (hm : m ≤ L+1) :
        ordinaryProj m (fun k => ip (p.slot k z) (T (p.slot 0 z))) =
        ordinaryProj m (fun k => ip z (g.read k (T (p.slot 0 z)))) := by
      induction m with
      | zero => rfl
      | succ m ih => rw [ordinaryProj, ordinaryProj, ih (by omega), p.pair m (by omega)]
    rw [h _ (Nat.le_refl _), p.last, ← g.project_test, hπ, p.zeroProj, q]

#print axioms Layout.project_test
#print axioms Probes.toSlotTests

end CCV.Ball
