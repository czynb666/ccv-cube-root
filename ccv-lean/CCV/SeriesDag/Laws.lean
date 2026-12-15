import CCV.SeriesDag.Base

namespace CCV.SeriesDag
open Sharing Series

def zlitB (W : Nat) (x : Int) : Build Bus :=
  parB W 1 (fun i => treeLitB ((x % radix W).toNat.testBit i))

/-- Arithmetic right shift is a read of the sign-extended bus. -/
def zshr (W k : Nat) (a : Bus) : Bus := fun i => a (min (i+k) (W-1))

/-- Proofs about the fixed operations below, instantiated by `alu`. -/
structure Alu : Prop where
  lit : ∀ {v ρ b d W x}, 0 < W → Signed W x →
    Spec v b (zlitB W x) W (fun a => Z v ρ (b+W) d W a x)
  extend : ∀ {v ρ b d W B a x}, B < W → Mantissa.Code v ρ b d B a x →
    Spec v b (lowB W B a) (lowN W) (fun r => Z v ρ (b+lowN W) (d+lowD) W r x)
  add : ∀ {v ρ b d W a c x y}, 0 < W → Z v ρ b d W a x → Z v ρ b d W c y → Signed W (x+y) →
    Spec v b (addB (rounds W) W a c) (addN (rounds W) W)
      (fun r => Z v ρ (b+addN (rounds W) W) (d+addD (rounds W)) W r (x+y))
  sub : ∀ {v ρ b d W a c x y}, 0 < W → Z v ρ b d W a x → Z v ρ b d W c y → Signed W (x-y) →
    Spec v b (subB (rounds W) W a c) (subN (rounds W) W)
      (fun r => Z v ρ (b+subN (rounds W) W) (d+subD (rounds W)) W r (x-y))
  shl : ∀ {v ρ b d W a x} (k : Nat), 0 < W → Z v ρ b d W a x → Signed W (x * radix k) →
    Spec v b (pushB W k a) (pushN W) (fun r => Z v ρ (b+pushN W) (d+pushD) W r (x * radix k))
  shr : ∀ {v ρ b d W a x} (k : Nat), 0 < W → Z v ρ b d W a x →
    Z v ρ b d W (zshr W k a) (x / radix k)
  choose : ∀ {v ρ b d W a c x y s t}, Bit v ρ b d s (.lit t) → Z v ρ b d W a x → Z v ρ b d W c y →
    Spec v b (chooseB W s a c) (chooseN W)
      (fun r => Z v ρ (b+chooseN W) (d+chooseD) W r (if t then x else y))

def zsumB (W n : Nat) := sumTreeB (rounds W) (rounds n) W n
def zsumN (W n : Nat) := sumTreeN (rounds W) (rounds n) W
def zsumD (W n : Nat) := sumTreeD (rounds W) (rounds n)

def dotH (W n : Nat) := rounds (2*W + rounds n)
def zdotB (W n : Nat) := sDotWordB (dotH W n) (rounds n) W n
def zdotN (W n : Nat) := sDotWordN (dotH W n) (rounds n) W n
def zdotD (W n : Nat) := dotWordD (dotH W n) (dotH W n) (rounds n)

structure Trees : Prop where
  sum : ∀ {v ρ b d W n} {a : Nat → Bus} {x : IVec}, 0 < W →
    (∀ i, i < n → Z v ρ b d W (a i) (x i)) → Signed W (isum n x) →
    Spec v b (zsumB W n a) (zsumN W n) (fun r => Z v ρ (b+zsumN W n) (d+zsumD W n) W r (isum n x))
  dot : ∀ {v ρ b d W n} {a c : Nat → Bus} {x y : IVec}, 0 < W →
    (∀ i, i < n → Z v ρ b d W (a i) (x i)) → (∀ i, i < n → Z v ρ b d W (c i) (y i)) →
    Signed W (isum n (fun i => x i * y i)) →
    Spec v b (zdotB W n a c) (zdotN W n)
      (fun r => Z v ρ (b+zdotN W n) (d+zdotD W n) W r (isum n (fun i => x i * y i)))

end CCV.SeriesDag
