import CCV.BuildCursor.Rank
import CCV.MixedCoefficients.PortTree
import CCV.Sharing.Rules

namespace CCV.FractionCursor
open Sharing MixedClear MixedCoefficients.Ports
open BuildCursor.Post (Hit hit_succ_iff)

def leaf (n : Nat) (e : Port) (f : Nat → Port) (a : Nat) := if a < n then f a else e

/-- A single leaf aliases its port. An internal subtree ends with its own
    addition block, immediately before the first free address `stop`. -/
def result (T m stop : Nat) (out : Nat → Port) (alias : Port) :=
  if T < 2 then alias else out (stop-m)

variable {B m : Nat} {out : Nat → Port}
  (sz : ∀ x y b, (plusB B x y b).size = m)
  (addr : ∀ x y b, (plusB B x y b).out = out b)

include sz in
private theorem tree_size_of (e : Port) (t n : Nat) (f : Nat → Port) (b : Nat) :
    (treeB B e t n f b).size = wordTreeN t m := by
  rw [tree_size, ← plus_size B e e b, sz]

include sz addr in
theorem tree_result (t n : Nat) (e : Port) (f : Nat → Port) (b : Nat) :
    (treeB B e t n f b).out =
      result (2^t) m (b+wordTreeN t m) out (leaf n e f 0) := by
  cases t with
  | zero => cases n <;> rfl
  | succ t =>
    rw [treeB, result, ite_eq_right (by rw [Nat.pow_succ]; have := Nat.two_pow_pos t; omega)]
    simp only [seqB, tree_size_of sz, addr, wordTreeN_succ, ← Nat.add_assoc,
      Nat.add_sub_cancel]

private theorem leaf_left {a n d : Nat} (e : Port) (f : Nat → Port) (ha : a < d) :
    leaf (min n d) e f a = leaf n e f a := by simp [leaf, Nat.lt_min, ha]

private theorem leaf_right (n d : Nat) (e : Port) (f : Nat → Port) (a : Nat) :
    leaf (n-min n d) e (fun j => f (min n d+j)) a = leaf n e f (d+a) := by
  by_cases h : d ≤ n
  · rw [Nat.min_eq_right h, leaf, leaf]
    split <;> split <;> first | rfl | omega
  · rw [Nat.min_eq_left (by omega), leaf, leaf, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem positive {T k u a : Nat} (h : Hit T k u a) : 0 < u :=
  h.1.symm ▸ Nat.two_pow_pos u.log2

include sz addr in
/-- The right child ends at the selected block's base `b+k*m`; the left
    child ends one right-subtree length earlier. -/
theorem hit_gate {t k u a j : Nat} (hit : Hit (2^t) k u a) (hj : j < m)
    (n : Nat) (e : Port) (f : Nat → Port) (b : Nat) :
    (treeB B e t n f b).gate (k*m+j) =
      (plusB B (result u m (b+k*m-(u-1)*m) out (leaf n e f a))
        (result u m (b+k*m) out (leaf n e f (a+u))) (b+k*m)).gate j := by
  induction t generalizing k a n f b with
  | zero =>
    have := positive hit
    have := hit.2.2.1
    omega
  | succ t ih =>
    rw [treeB]
    simp only [seqB, tree_size_of sz]
    have hu := positive hit
    rcases hit_succ_iff.mp hit with ⟨hl,hloc⟩ | ⟨hl,_,hloc,ha⟩ | ⟨hk,he,ha⟩
    · have h := hloc.2.2.1
      rw [ite_eq_left (show k*m+j < wordTreeN t m from lane_bound hl hj), ih hloc,
        leaf_left e f (by omega), leaf_left e f (by omega)]
    · let d := 2^t - 1
      have shift : d * m + (k-d)*m = k*m := by rw [← Nat.add_mul, Nat.add_sub_of_le hl]
      have left : wordTreeN t m = d*m := rfl
      have right : (k-d)*m+j < d*m := lane_bound (by unfold d; omega) hj
      have base : b + d*m + (k-d)*m = b + k*m := by omega
      have pos : k*m+j-d*m = (k-d)*m+j := by omega
      rw [left, ite_eq_right (by omega), pos, ite_eq_left right,
        ih hloc, base, leaf_right, leaf_right, Nat.add_sub_of_le ha,
        ← Nat.add_assoc (2^t) (a-2^t) u, Nat.add_sub_of_le ha]
    · subst k u a
      have eq : 2 * (2^t-1) * m = wordTreeN t m + wordTreeN t m := by
        rw [Nat.mul_assoc, Nat.two_mul]; rfl
      rw [eq, ite_eq_right (by omega), ite_eq_right (by omega),
        show wordTreeN t m + wordTreeN t m + j - wordTreeN t m - wordTreeN t m = j by omega,
        tree_result sz addr, tree_result sz addr, leaf_left e f (Nat.two_pow_pos t),
        leaf_right, Nat.add_zero, Nat.zero_add, ← Nat.add_assoc b,
        show b + wordTreeN t m + wordTreeN t m - (2^t-1)*m = b + wordTreeN t m
          from Nat.add_sub_cancel _ _]

#print axioms tree_result
#print axioms hit_gate

end CCV.FractionCursor
