import CCV.MixedDag.Defs

namespace CCV.MixedDag
open Sharing Series SeriesDag MixedSeries

/-- Only the original data and the *masked* vectors at round boundaries. -/
structure Bounds (m n H : Nat) (F : System Int) : Prop where
  inputs : SmallSystem n H F
  ends : ∀ r, r < rounds (n+1) → SmallVec n H (iterate m n F (r+1))

variable {m n H r W w b d : Nat} {F : System Int} {p : System Bus}
  {v : Trace} {ρ : Env} {x : IVec} {a : Lines} {c : Bus} {t : Int}

theorem Bounds.at_round (h : Bounds m n H F) (hr : r ≤ rounds (n+1)) :
    SmallVec n H (iterate m n F r) := by
  cases r with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ r => exact h.ends r hr

/-- `rounds (|t|+1)` is the magnitude bit length, zero for zero. The
    working estimates also allow the endpoint `|t| = 2^H`. -/
theorem Bounds.of_bits
    (hu : ∀ i, i < n → (F.u i).natAbs < 2^H)
    (ha : ∀ i, i < n → ∀ j, j < n → (F.A i j).natAbs < 2^H)
    (hq : ∀ i, i < n → ∀ j, j < n → ∀ k, k < n → (F.Q i j k).natAbs < 2^H)
    (he : ∀ r, r < rounds (n+1) → ∀ i, i < n → (iterate m n F (r+1) i).natAbs < 2^H) :
    Bounds m n H F :=
  ⟨⟨fun i hi => Nat.le_of_lt (hu i hi), fun i hi j hj => Nat.le_of_lt (ha i hi j hj),
    fun i hi j hj k hk => Nat.le_of_lt (hq i hi j hj k hk)⟩,
    fun r hr i hi => Nat.le_of_lt (he r hr i hi)⟩

theorem port_signed (ht : t.natAbs ≤ 2^H) : Signed (H+2) t := by
  change -((2^(H+1) : Nat) : Int) ≤ t ∧ t < ((2^(H+1) : Nat) : Int)
  have := Nat.two_pow_pos H
  rw [Nat.pow_succ]
  omega

theorem port_le_work (n H : Nat) : H+2 ≤ workWidth n H := by unfold workWidth; omega

/-- Widening a nonempty signed bus only repeats the sign address. -/
theorem widen_spec (hc : Z v ρ b d w c t) (hw : 0 < w) (h : w ≤ W) :
    Z v ρ b d W (signWire w 0 c) t := by
  obtain ⟨f,hf,rfl⟩ := hc
  refine ⟨Words.signPad w f, ?_, Words.sval_signPad ρ h f⟩
  intro i _
  simp only [signWire, Words.signPad, ite_eq_right (Nat.ne_of_gt hw)]
  exact hf _ (by omega)

def padSystem (w : Nat) (p : System Bus) : System Bus where
  u i := signWire w 0 (p.u i)
  A i j := signWire w 0 (p.A i j)
  Q i j k := signWire w 0 (p.Q i j k)

theorem ZSystem.pad (hp : ZSystem v ρ b d w n p F) (hw : 0 < w) (h : w ≤ W) :
    ZSystem v ρ b d W n (padSystem w p) F where
  u i hi := widen_spec (hp.u i hi) hw h
  A i hi j hj := widen_spec (hp.A i hi j hj) hw h
  Q i hi j hj k hk := widen_spec (hp.Q i hi j hj k hk) hw h

theorem ZVec.ports (ha : ZVec v ρ b d (workWidth n H) n a x) (hx : SmallVec n H x) :
    ZVec v ρ b d (H+2) n a x := fun i hi =>
  (ha i hi).narrow (Nat.succ_pos _) (port_le_work n H) (port_signed (hx i hi))

/-- Both sides of this block expose `H+2` bits, including the sign. -/
def compactB (m n H : Nat) (p : System Bus) : Build Lines :=
  solveB m n H (padSystem (H+2) p)

#print axioms Bounds.of_bits
#print axioms ZSystem.pad
#print axioms ZVec.ports

end CCV.MixedDag
