import CCV.MixedBridge.Bounds
import CCV.MixedSeries.Rescale
import CCV.Sharing.Poly

namespace CCV.MixedBridge
open Series MixedSeries MixedDag Words Sharing

def ShortEntry (b : Nat) (r : Fraction) := r.num.natAbs ≤ 2^b ∧ r.den ≤ 2^b

structure SmallInput (n b : Nat) (R : System Fraction) : Prop where
  source : ∀ i, i < n → ShortEntry b (R.u i)
  linear : ∀ i, i < n → ∀ j, j < n → ShortEntry b (R.A i j)
  quad : ∀ i, i < n → ∀ j, j < n → ∀ k, k < n → ShortEntry b (R.Q i j k)

def denBits (n b : Nat) := (b + (b + b*n)*n)*n
def coefBits (n b : Nat) := b + (denBits n b + denBits n b * (2*n+1))
def bits (n b : Nat) := budget n (coefBits n b)

variable {n b m d i t : Nat} {R : System Fraction} {F : System Rat}

theorem prod_bound {f : Nat → Nat} (h : ∀ j, j < n → f j ≤ 2^b) :
    natProd n f ≤ 2^(b*n) := by
  induction n with
  | zero => simp [natProd_zero]
  | succ n ih =>
    rw [natProd_succ, Nat.mul_succ, Nat.pow_add]
    exact Nat.mul_le_mul (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem common_bound (h : SmallInput n b R) : common n R ≤ 2^denBits n b := by
  unfold common denBits
  apply prod_bound; intro j hj
  rw [rowDen, Nat.pow_add]
  refine Nat.mul_le_mul (h.source j hj).2 (prod_bound ?_)
  intro k hk
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (h.linear j hj k hk).2 (prod_bound (fun l hl => (h.quad j hj k hk l hl).2))

theorem clear_bound {a : Fraction} (ha : ShortEntry b a) (hd : d ≤ 2^denBits n b) (hi : i < n) :
    (MixedSeries.clear d (weight m i) t a).natAbs ≤ 2^coefBits n b := by
  unfold MixedSeries.clear
  split
  · rw [Int.natAbs_mul, Int.natAbs_natCast, coefBits, Nat.pow_add, Nat.pow_add]
    have he := Nat.le_trans (Nat.div_le_self d a.den) hd
    have ht : weight m i - t - 1 ≤ 2*n+1 := by have := weight_bound m i; omega
    refine Nat.mul_le_mul ha.1 (Nat.mul_le_mul he ?_)
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left hd _) (Nat.pow_le_pow_right (Nat.two_pow_pos _) ht)
  · exact Nat.zero_le _

theorem coef_bound (m : Nat) (h : SmallInput n b R) :
    SmallSystem n (coefBits n b) (integer m n R) := by
  have hd := common_bound h
  exact ⟨fun i hi => clear_bound (h.source i hi) hd hi,
    fun i hi j hj => clear_bound (h.linear i hi j hj) hd hi,
    fun i hi j hj k hk => clear_bound (h.quad i hi j hj k hk) hd hi⟩

theorem fits (h : SmallInput n b R) (hp : Presents n R F) (ho : Ordered m n F) :
    Bounds m n (bits n b) (integer m n R) := bounds (hp.ordered ho) (coef_bound m h)

theorem bits_poly {n b : Nat → Nat} (hn : Poly n) (hb : Poly b) :
    Poly (fun j => bits (n j) (b j)) := by
  have hd : Poly (fun j => denBits (n j) (b j)) :=
    (hb.add ((hb.add (hb.mul hn)).mul hn)).mul hn
  have ht := ((Poly.const 2).mul hn).add (Poly.const 1)
  have he : Poly (fun j => coefBits (n j) (b j)) := hb.add (hd.add (hd.mul ht))
  exact ht.mul (((he.add hn).add hn).add (Poly.const 2))

#print axioms common_bound
#print axioms coef_bound
#print axioms fits
#print axioms bits_poly

end CCV.MixedBridge
