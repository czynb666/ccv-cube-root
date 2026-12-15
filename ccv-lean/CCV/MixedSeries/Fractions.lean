import CCV.MixedSeries.System
import CCV.Words.ProductsPow

namespace CCV.MixedSeries
open Words

/-- Not necessarily reduced. The denominator is a circuit output, not advice. -/
structure Fraction where
  num : Int
  den : Nat

def Represents (a : Fraction) (x : Rat) : Prop := 0 < a.den ∧ x * (a.den : Rat) = (a.num : Rat)

structure Presents (n : Nat) (R : System Fraction) (F : System Rat) : Prop where
  source : ∀ i, i < n → Represents (R.u i) (F.u i)
  linear : ∀ i, i < n → ∀ j, j < n → Represents (R.A i j) (F.A i j)
  quad : ∀ i, i < n → ∀ j, j < n → ∀ k, k < n → Represents (R.Q i j k) (F.Q i j k)

def Fraction.ofRat (x : Rat) : Fraction := ⟨x.num, x.den⟩

theorem Fraction.rep (x : Rat) : Represents (ofRat x) x := by
  have h := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div, Rat.intCast_natCast] at h
  exact ⟨x.den_pos, (congrArg (· * (x.den : Rat)) h.symm).trans
    (Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr x.den_pos)))⟩

def present (F : System Rat) : System Fraction :=
  ⟨fun i => .ofRat (F.u i), fun i j => .ofRat (F.A i j), fun i j k => .ofRat (F.Q i j k)⟩

theorem present_eq (n : Nat) (F : System Rat) : Presents n (present F) F :=
  ⟨fun _ _ => Fraction.rep _, fun _ _ _ _ => Fraction.rep _, fun _ _ _ _ _ _ => Fraction.rep _⟩

def rowDen (n : Nat) (R : System Fraction) (i : Nat) :=
  (R.u i).den * natProd n (fun j => (R.A i j).den * natProd n (fun k => (R.Q i j k).den))

def common (n : Nat) (R : System Fraction) := natProd n (rowDen n R)

variable {m n i j k d : Nat} {R : System Fraction} {F : System Rat}

theorem prod_pos {f : Nat → Nat} (h : ∀ i, i < n → 0 < f i) : 0 < natProd n f := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem prod_factor (f : Nat → Nat) (hi : i < n) : f i ∣ natProd n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [natProd_succ]
    by_cases h : i = n
    · subst i; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

theorem Presents.positive (h : Presents n R F) : 0 < common n R := by
  refine prod_pos fun i hi => Nat.mul_pos (h.source i hi).1 (prod_pos fun j hj => ?_)
  exact Nat.mul_pos (h.linear i hi j hj).1 (prod_pos fun k hk => (h.quad i hi j hj k hk).1)

theorem divides (R : System Fraction) (hi : i < n) :
    (R.u i).den ∣ common n R ∧ ∀ j, j < n → (R.A i j).den ∣ common n R ∧
      ∀ k, k < n → (R.Q i j k).den ∣ common n R := by
  have h := prod_factor (rowDen n R) hi
  unfold rowDen at h
  refine ⟨Nat.dvd_trans (Nat.dvd_mul_right ..) h,fun j hj => ?_⟩
  have e := Nat.dvd_trans (prod_factor (fun j => (R.A i j).den *
      natProd n (fun k => (R.Q i j k).den)) hj) (Nat.dvd_trans (Nat.dvd_mul_left ..) h)
  exact ⟨Nat.dvd_trans (Nat.dvd_mul_right ..) e, fun k hk =>
    Nat.dvd_trans (prod_factor (fun k => (R.Q i j k).den) hk) (Nat.dvd_trans (Nat.dvd_mul_left ..) e)⟩

def clear (d e t : Nat) (a : Fraction) : Int :=
  if t < e then a.num * ((d / a.den * d^(e-t-1) : Nat) : Int) else 0

def integer (m n : Nat) (R : System Fraction) : System Int :=
  let d := common n R
  ⟨fun i => clear d (weight m i) 0 (R.u i),
   fun i j => clear d (weight m i) (weight m j) (R.A i j),
   fun i j k => clear d (weight m i) (weight m j + weight m k) (R.Q i j k)⟩

def power (d e : Nat) : Rat := ((d^e : Nat) : Rat)

theorem power_add (d e t : Nat) : power d (e+t) = power d e * power d t := by
  rw [power, Nat.pow_add, Rat.natCast_mul]; rfl

theorem power_pos (hd : 0 < d) (e : Nat) : 0 < power d e := Rat.natCast_pos.mpr (Nat.pow_pos hd)

theorem clear_exact {a : Fraction} {x : Rat} {t e : Nat} (h : Represents a x)
    (hd : a.den ∣ d) (ht : x ≠ 0 → t < e) :
    (clear d e t a : Rat) * power d t = x * power d e := by
  unfold clear
  split
  next he =>
    have hz : a.den * ((d / a.den * d^(e-t-1)) * d^t) = d^e := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_div_cancel' hd, Nat.mul_assoc,
        ← Nat.pow_add, Nat.mul_comm d, ← Nat.pow_succ, show (e-t-1+t).succ = e by omega]
    rw [Rat.intCast_mul, Rat.intCast_natCast, ← h.2, Rat.mul_assoc, Rat.mul_assoc]
    simp only [power, ← Rat.natCast_mul, hz]
  next he =>
    have hx := Classical.byContradiction (fun hne : x ≠ 0 => he (ht hne))
    rw [hx,Rat.intCast_zero,Rat.zero_mul,Rat.zero_mul]

theorem clear_zero {a : Fraction} {e t : Nat} (h : Represents a 0) : clear d e t a = 0 := by
  have hn : a.num = 0 := by
    have h0 : (a.num : Rat) = 0 := h.2.symm.trans (Rat.zero_mul _)
    exact Int.le_antisymm (Rat.intCast_le_intCast.mp (by rw [h0,Rat.intCast_zero]; exact Rat.le_refl))
      (Rat.intCast_le_intCast.mp (by rw [h0,Rat.intCast_zero]; exact Rat.le_refl))
  simp [clear,hn]

theorem Presents.ordered (h : Presents n R F) (ho : Ordered m n F) : Ordered m n (integer m n R) := by
  refine ⟨ho.pos,?_,?_⟩
  · intro i hi j hj nz
    apply ho.linear i hi j hj
    intro hz
    have e := h.linear i hi j hj
    rw [hz] at e
    exact nz (clear_zero e)
  · intro i hi j hj k hk nz
    apply ho.quad i hi j hj k hk
    intro hz
    have e := h.quad i hi j hj k hk
    rw [hz] at e
    exact nz (clear_zero e)

#print axioms Presents.positive
#print axioms divides
#print axioms clear_exact
#print axioms Presents.ordered

end CCV.MixedSeries
