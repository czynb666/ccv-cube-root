import CCV.MixedCoefficients.Matrix
import CCV.Congruence.Storage
import CCV.Spin.Round

namespace CCV.MixedCoefficients
open CCV.Spin CCV.Sharing CCV.Model

abbrev WordsIn (k : Nat) := Int × (Fin k → Int)

variable {k p b : Nat}

/-- Only the scalar and the free coordinates are stored, with a shared dyadic scale. -/
structure Stored (p b : Nat) (u : WordsIn k) (v : Coordinates.Data k) : Prop where
  a : v.1 * (2 : Rat)^p = (u.1 : Rat) ∧ u.1.natAbs ≤ 2^b
  z : ∀ i, v.2 i * (2 : Rat)^p = (u.2 i : Rat) ∧ (u.2 i).natAbs ≤ 2^b

def freeAt {α : Type} [Zero α] (z : Fin k → α) (i : Nat) : α :=
  if h : i < k then z ⟨i,h⟩ else 0

def dyadic (p : Nat) (s : Int) : MixedSeries.Fraction := ⟨s, 2^p⟩

/-- Sum the signed numerators once, without multiplying identical denominators. -/
def load (p : Nat) (u : WordsIn k) : FMat (k+1) :=
  ⟨dyadic p u.1, fun i => if h : i.val < k then dyadic p (u.2 ⟨i.val,h⟩)
    else fneg (dyadic p (Series.isum k (freeAt u.2)))⟩

def loadBits (k p b : Nat) := k+b+p

private theorem good_dyadic {x : Rat} {s : Int}
    (h : x * (2 : Rat)^p = (s : Rat) ∧ s.natAbs ≤ 2^b) :
    Good (b+p) (dyadic p s) x := by
  refine ⟨⟨Nat.two_pow_pos p, ?_⟩, Nat.le_trans h.2 ?_, ?_⟩
  · simpa only [dyadic, Rat.natCast_pow, Rat.natCast_ofNat] using h.1
  · exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right b p)
  · exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left p b)

private theorem total_scaled {n : Nat} {z : Nat → Int} {x : Nat → Rat}
    (h : ∀ i, i < n → x i * (2 : Rat)^p = (z i : Rat)) :
    Ball.total n x * (2 : Rat)^p = (Series.isum n z : Rat) := by
  induction n with
  | zero => rw [Ball.total, Series.isum, Rat.zero_mul, Rat.intCast_zero]
  | succ n ih =>
    rw [Ball.total, Series.isum, Rat.add_mul, Rat.intCast_add,
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem decode_last (v : Coordinates.Data k) :
    (Coordinates.decode v).z (Fin.last k) = -Ball.total k (freeAt v.2) := by
  let z : Z (k+1) := fun i => freeAt v.2 i.val
  change freeAt v.2 k - Four.spike (Fin.last k) (Four.sum z) (Fin.last k) = _
  rw [Four.spike, ite_eq_left rfl, Grid.sum_total z (freeAt v.2) (fun _ => rfl), Ball.total,
    show freeAt v.2 k = 0 by simp [freeAt], Rat.add_zero]
  grind

theorem good_load {u : WordsIn k} {v : Coordinates.Data k} (h : Stored p b u v) :
    MGood (loadBits k p b) (load p u) (Coordinates.decode v) := by
  have hw : b+p ≤ loadBits k p b := by unfold loadBits; omega
  refine ⟨(good_dyadic h.a).mono hw, ?_⟩
  intro i
  by_cases hi : i.val < k
  · simp only [load, dite_eq_left hi, Coordinates.decode, Grid.coord _ _ i hi]
    exact (good_dyadic (h.z _)).mono hw
  · have he : i = Fin.last k := Fin.ext (by change i.val = k; omega)
    subst i
    simp only [load, dite_eq_right hi, decode_last]
    refine (good_dyadic (b := k+b) ⟨total_scaled ?_, MixedDag.SmallVec.isum_bound ?_⟩).neg
    · intro j hj
      simp only [freeAt, dite_eq_left hj]
      exact (h.z _).1
    · intro j hj
      simp only [freeAt, dite_eq_left hj]
      exact (h.z _).2

def mbasis (k c : Nat) : FMat (k+1) :=
  load (k := k) 0 (if c = 0 then 1 else 0, fun i => if c = i.val+1 then 1 else 0)

def basisBits (k : Nat) := loadBits k 0 0

theorem good_basis (k c : Nat) :
    MGood (basisBits k) (mbasis k c) (MixedTensor.basis k c) := by
  unfold basisBits mbasis MixedTensor.basis
  apply good_load
  constructor
  · dsimp only
    split <;> simp [Rat.pow_zero, Rat.mul_one]
  · intro i
    dsimp only
    split <;> simp [Rat.pow_zero, Rat.mul_one]

theorem loadBits_poly {k p b : Nat → Nat} (hk : Poly k) (hp : Poly p) (hb : Poly b) :
    Poly (fun n => loadBits (k n) (p n) (b n)) := (hk.add hb).add hp

theorem basisBits_poly {k : Nat → Nat} (hk : Poly k) : Poly (fun n => basisBits (k n)) :=
  loadBits_poly hk (Poly.const 0) (Poly.const 0)

private theorem fits_entry {e : Nat} {x : Rat} (h : Series.Fits p e x) :
    x * (2 : Rat)^p = (Series.encode p x : Rat) ∧
      (Series.encode p x).natAbs ≤ 2^(p+e+1) := by
  constructor
  · exact (congrArg (· * (2 : Rat)^p) h.1.symm).trans
      (Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide))))
  · have hr := h.2
    unfold Series.radix at hr
    omega

open CCV.Congruence

variable (hn : 3 ≤ k+1) {x : Nat → Bool} {gs : List (Gate (k+1))}
  {s : Store (Val (k+1))} {j i : Nat}

def stateWords (x : Nat → Bool) (gs : List (Gate (k+1))) (j i : Nat) : WordsIn k :=
  let v := Congruence.state hn x gs j i
  (Series.encode (Params.bits gs) v.1, fun a => Series.encode (Params.bits gs) (v.2 a))

theorem stored_state (ok : run x gs = some s) (hj : j ≤ Params.stages gs)
    (hi : i < (Lift.Mixed.net x gs).rows.length) :
    Stored (Params.bits gs) (Params.bits gs + (Params.stages gs+4) + 1)
      (stateWords hn x gs j i) (Congruence.state hn x gs j i) := by
  refine ⟨fits_entry (Congruence.state_fits hn ok hj hi (Fin.last k)).1, ?_⟩
  intro a
  have ha := (Congruence.state_fits hn ok hj hi a.castSucc).2
  rw [Coordinates.decode, Grid.coord _ _ _ a.isLt] at ha
  exact fits_entry ha

#print axioms good_load
#print axioms good_basis
#print axioms loadBits_poly
#print axioms basisBits_poly
#print axioms stored_state

end CCV.MixedCoefficients
