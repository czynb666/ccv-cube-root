import CCV.MixedSeries.Algorithm
import CCV.SeriesDag.MatrixStep
import CCV.SeriesDag.Alu
import CCV.SeriesDag.Trees

namespace CCV.MixedDag
open Sharing Series SeriesDag MixedSeries

abbrev Lines := Nat → Bus

def ZVec (v : Trace) (ρ : Env) (b d W n : Nat) (a : Lines) (x : IVec) : Prop :=
  ∀ i, i < n → Z v ρ b d W (a i) (x i)

structure ZSystem (v : Trace) (ρ : Env) (b d W n : Nat) (p : System Bus) (F : System Int) : Prop where
  u : ZVec v ρ b d W n p.u F.u
  A : ZMat v ρ b d W n n p.A F.A
  Q : ∀ i, i < n → ZMat v ρ b d W n n (p.Q i) (F.Q i)

variable {v : Trace} {ρ : Env} {b d W n b' d' : Nat} {a : Lines} {x : IVec}
  {p : System Bus} {F : System Int}

theorem ZVec.mono (h : ZVec v ρ b d W n a x) (hb : b ≤ b') (hd : d ≤ d') :
    ZVec v ρ b' d' W n a x := fun i hi => (h i hi).mono hb hd

theorem ZSystem.mono (h : ZSystem v ρ b d W n p F) (hb : b ≤ b') (hd : d ≤ d') :
    ZSystem v ρ b' d' W n p F :=
  ⟨h.u.mono hb hd, h.A.mono hb hd, fun i hi => (h.Q i hi).mono hb hd⟩

def SmallVec (n H : Nat) (x : IVec) : Prop := ∀ i, i < n → (x i).natAbs ≤ 2^H

structure SmallSystem (n H : Nat) (F : System Int) : Prop where
  u : SmallVec n H F.u
  A : ∀ i, i < n → SmallVec n H (F.A i)
  Q : ∀ i, i < n → ∀ j, j < n → SmallVec n H (F.Q i j)

def workWidth (n H : Nat) := 2^rounds n * (2*H + 2*n + 4) + H + n + 2

theorem workWidth_pos (n H : Nat) : 0 < workWidth n H := by unfold workWidth; omega

structure FormFits (W m n : Nat) (F : System Int) (x : IVec) : Prop where
  coeff : ∀ i, i < n → ∀ j, j < n → ∀ k, k < n → Signed W (directed m F i j k)
  terms : ∀ i, i < n → ∀ j, j < n → SumFits W n (fun k => directed m F i j k * x k)
  entry : ∀ i, i < n → ∀ j, j < n → Signed W (matrix m n F x i j)

structure LinFits (W n : Nat) (A : IMat) (u : IVec) : Prop where
  unit : Signed W (radix 0)
  products : ∀ r, r < rounds n → ∀ i, i < n → ∀ j, j < n →
    let U := idbl 0 n A r
    SumFits W n (fun k => U.1 i k * U.1 k j) ∧
    SumFits W n (fun k => U.1 i k * U.2 k j) ∧
    Signed W (U.2 i j * radix 0) ∧
    Signed W (U.2 i j * radix 0 + imm n U.1 U.2 i j)
  last : ∀ i, i < n → SumFits W n (fun j => (idbl 0 n A (rounds n)).2 i j * u j)

end CCV.MixedDag
