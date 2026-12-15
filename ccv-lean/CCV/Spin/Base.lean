import CCV.Four.Base
import CCV.Four.ChargeScalar
import CCV.Ball.Base

namespace CCV.Spin

open CCV.Ball

abbrev Z (n : Nat) := Fin n → Rat

variable {n : Nat}

def d (n : Nat) : Rat := 2 * Four.sigma n

theorem d_pos (hn : 2 ≤ n) : 0 < d n := Rat.mul_pos (by decide) (Four.sigma_pos hn)

theorem d_eq (n : Nat) : d n = (n : Rat) / ((n : Rat) - 1) := by
  simp only [d, Four.sigma, Rat.div_def, Rat.inv_mul_rev]
  have := Rat.mul_inv_cancel (2 : Rat) (by decide)
  grind

def dot (z y : Z n) : Rat := d n * Four.sum (fun i => z i * y i)

def normal (i : Fin n) : Z n := fun j => Four.spike i 1 j - 1 / (n : Rat)

/-- The full spin factor. The plane used by the circuit is its centered subspace. -/
structure Mat (n : Nat) where
  a : Rat
  z : Z n

theorem Mat.ext {A B : Mat n} (ha : A.a = B.a) (hz : ∀ i, A.z i = B.z i) : A = B := by
  have h := funext hz
  cases A; cases B
  simp only [Mat.mk.injEq]
  exact ⟨ha, h⟩

def Centered (A : Mat n) : Prop := Four.sum A.z = 0
def scalar (t : Rat) : Mat n := ⟨t, fun _ => 0⟩
def add (A B : Mat n) : Mat n := ⟨A.a + B.a, Four.plus A.z B.z⟩
def sub (A B : Mat n) : Mat n := ⟨A.a - B.a, fun i => A.z i - B.z i⟩
def scl (t : Rat) (A : Mat n) : Mat n := ⟨t * A.a, Four.scale t A.z⟩
def hat (A : Mat n) : Mat n := ⟨A.a, fun i => -A.z i⟩
def det (A : Mat n) : Rat := A.a * A.a - dot A.z A.z
def inv (A : Mat n) : Mat n := scl (det A)⁻¹ (hat A)
def jordan (A B : Mat n) : Mat n :=
  ⟨A.a * B.a + dot A.z B.z, fun i => A.a * B.z i + B.a * A.z i⟩
def compress (S A : Mat n) : Mat n :=
  sub (scl 2 (jordan S (jordan S A))) (jordan (jordan S S) A)

def G (i : Fin n) : Mat n := ⟨0, normal i⟩
def P (i : Fin n) : Mat n := ⟨1/2, Four.scale (1/2) (normal i)⟩
def Q (i : Fin n) : Mat n := hat (P i)
def ellP (i : Fin n) (A : Mat n) : Rat := A.a + dot (normal i) A.z
def ellQ (i : Fin n) (A : Mat n) : Rat := A.a - dot (normal i) A.z

/-- A linear family of self-adjoint square roots. The concrete rational tensor
    realization is separate from the consequences for operators. -/
structure Rep (n : Nat) (V : Type) [Space V] where
  W : Z n → V → V
  f : V
  ext : ∀ {u v : V}, (∀ t, ip t u = ip t v) → u = v
  null : ∀ {u : V}, N u = 0 → ∀ t, ip t u = 0
  unit : N f = 1
  off : ∀ z, ip f (W z f) = 0
  sa : ∀ z, SA (W z)
  add : ∀ z y u, W (Four.plus z y) u = addV (W z u) (W y u)
  smul : ∀ r z u, W (Four.scale r z) u = smulV r (W z u)
  square : ∀ z u, W z (W z u) = smulV (dot z z) u

variable {V : Type} [Space V] (R : Rep n V)

def Rep.op (A : Mat n) (u : V) : V := addV (smulV A.a u) (R.W A.z u)
def Rep.LE (A B : Mat n) : Prop := ∀ u, q (R.op A) u ≤ q (R.op B) u
def Rep.PD (A : Mat n) : Prop := ∀ u, 0 < N u → 0 < q (R.op A) u

end CCV.Spin
