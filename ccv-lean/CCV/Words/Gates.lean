import CCV.Words.Carry
import CCV.Words.Products

namespace CCV.Words.Bits

open Wire
variable {H t d k n : Nat} {x y : Word}

theorem adds (ht : t ≤ 2^H) : AddsAt (add H) t := fun ρ => val_add ρ ht

theorem addsDepth (ht : t ≤ 2^H) : AddDepthAt (add H) t (2*H+4) := by
  intro d x y hx hy
  rw [← Nat.add_assoc]
  exact shallow_add ht hx hy

/-- This is the actual partial-product tree, with full `2*t` output before narrowing. -/
def times (H t : Nat) (x y : Word) : Word := mulWord (add H) H t x y

theorem times_full (ρ : Nat → Bool) (ht : 2*t ≤ 2^H) (x y : Word) :
    val ρ (2*t) (times H t x y) = val ρ t x * val ρ t y :=
  val_mulWord ρ (adds ht) (by omega) x y

theorem times_val (ρ : Nat → Bool) (ht : 2*t ≤ 2^H) (x y : Word) :
    val ρ t (times H t x y) = (val ρ t x * val ρ t y) % 2^t := by
  rw [narrow ρ _ (show t ≤ 2*t by omega), times_full ρ ht]

theorem times_exact (ρ : Nat → Bool) (ht : 2*t ≤ 2^H)
    (h : val ρ t x * val ρ t y < 2^t) :
    val ρ t (times H t x y) = val ρ t x * val ρ t y := by
  rw [times_val ρ ht, Nat.mod_eq_of_lt h]

theorem times_full_depth (ht : 2*t ≤ 2^H) (hx : Shallow t x d) (hy : Shallow t y d) :
    Shallow (2*t) (times H t x y) (d + 1 + H * (2*H+4)) :=
  shallow_mulWord (addsDepth ht) hx hy

/-- A common upper bound, proved below from the component expressions. -/
def layer (H : Nat) := H * (2*H+4) + 2*H + 9

theorem times_depth (ht : 2*t ≤ 2^H) (hx : Shallow t x d) (hy : Shallow t y d) :
    Shallow t (times H t x y) (d + layer H) := by
  intro i hi
  have e := times_full_depth ht hx hy i (by omega)
  unfold layer
  omega

theorem plus_depth (ht : t ≤ 2^H) (hx : Shallow t x d) (hy : Shallow t y d) :
    Shallow t (add H x y) (d + layer H) :=
  (shallow_add ht hx hy).mono (by unfold layer; omega)

theorem minus_depth (H : Nat) (hx : Shallow t x d) (hy : Shallow t y d) :
    Shallow t (sub H x y) (d + layer H) :=
  (shallow_sub H hx hy).mono (by unfold layer; omega)

theorem compare_depth (H : Nat) (hx : Shallow t x d) (hy : Shallow t y d) :
    (ule H t x y).depth ≤ d + layer H :=
  Nat.le_trans (depth_ule H hx hy) (by unfold layer; omega)

theorem select_depth {c : Expr} (H : Nat) (hc : c.depth ≤ d)
    (hx : Shallow t x d) (hy : Shallow t y d) : Shallow t (choose c x y) (d + layer H) :=
  (choose_depth hc hx hy).mono (by unfold layer; omega)

theorem dot_val (ρ : Nat → Bool) (ht : 2*t+k ≤ 2^H) (hn : n ≤ 2^k) (x y : Nat → Word) :
    val ρ (2*t+k) (dotWord (add H) H k t n x y) =
      natSum n (fun i => val ρ t (x i) * val ρ t (y i)) :=
  val_dotWord ρ (adds (by omega)) (adds ht) (by omega) hn x y

theorem dot_depth {x y : Nat → Word} (ht : 2*t+k ≤ 2^H)
    (hx : ∀ i, i < n → Shallow t (x i) d) (hy : ∀ i, i < n → Shallow t (y i) d) :
    Shallow (2*t+k) (dotWord (add H) H k t n x y) (d+1+H*(2*H+4)+k*(2*H+4)) :=
  shallow_dotWord (addsDepth (by omega)) (addsDepth ht) hx hy

#print axioms times_full
#print axioms times_val
#print axioms times_full_depth
#print axioms dot_val
#print axioms dot_depth

end CCV.Words.Bits
