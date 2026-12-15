import CCV.MixedSchedule.ReadoutInt
import CCV.SeriesDag.AluWord

namespace CCV.MixedSchedule.Readout

open Words
open Series (rounds rounds_cover)

/-- At level zero, leave space for sign, constants through 9, and a sum of n
    entries. Every arithmetic level doubles the signed width. -/
def work (P n k : Nat) := 2^k * (width P n + rounds n + 5)
def height (P n : Nat) := rounds (work P n 8 + n)
def latency (P n k : Nat) := k * Words.Bits.layer (height P n)

structure Bus (P n k : Nat) where
  raw : Word
  shallow : Shallow (work P n k) raw (latency P n k)

namespace Bus

variable {P n j k : Nat}

def value (x : Bus P n k) (ρ : Nat → Bool) := sval ρ (work P n k) x.raw

private theorem base (P n : Nat) : work P n 0 = width P n + rounds n + 5 := by
  rw [work, Nat.pow_zero, Nat.one_mul]

private theorem mono (P n : Nat) (h : j ≤ k) : work P n j ≤ work P n k :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

private theorem next (P n k : Nat) : work P n (k+1) = 2 * work P n k := by
  rw [work, Nat.pow_succ, Nat.mul_comm (2^k), Nat.mul_assoc, work]

private theorem delay (P n k : Nat) :
    latency P n (k+1) = latency P n k + Bits.layer (height P n) := Nat.succ_mul ..

private theorem room (P n : Nat) (h : k ≤ 8) : work P n k ≤ 2^height P n :=
  Nat.le_trans (mono P n h) (Nat.le_trans (Nat.le_add_right ..) (rounds_cover _))

def input (P n : Nat) (addr : Nat → Nat) : Bus P n 0 :=
  ⟨signPad (width P n) (fun i => .var (addr i)),
    shallow_signPad _ (fun _ _ => Nat.zero_le _)⟩

theorem input_val (ρ : Nat → Bool) (P n : Nat) (addr : Nat → Nat) :
    (input P n addr).value ρ = sval ρ (width P n) (fun i => .var (addr i)) := by
  simp only [input, value]
  exact sval_signPad ρ (show width P n ≤ work P n 0 by rw [base]; omega)
    (fun i => .var (addr i))

def num (P n c : Nat) (_hc : c ≤ n + 9 := by omega) : Bus P n 0 :=
  ⟨fun i => .lit (((c : Int) % Series.radix (work P n 0)).toNat.testBit i),
    fun _ _ => Nat.zero_le _⟩

theorem num_val (ρ : Nat → Bool) (P n c : Nat) (hc : c ≤ n+9) :
    (num P n c hc).value ρ = (c : Int) := by
  apply SeriesDag.sval_literal
  rw [base, Words.fitsSigned_succ]
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show rounds n + 4 ≤ width P n + rounds n + 4 by omega)
  rw [Nat.pow_add 2 (rounds n) 4] at bound
  have := rounds_cover n
  have := Nat.two_pow_pos (rounds n)
  omega

def gridWord (P n : Nat) : Bus P n 0 := ⟨Wire.unitAt (bits P n), Wire.unit_depth _⟩

theorem grid_val (ρ : Nat → Bool) (P n : Nat) :
    (gridWord P n).value ρ = Series.radix (bits P n) := by
  have h : bits P n < width P n + rounds n + 4 := by unfold width; omega
  simp only [value, gridWord, base, sval, Wire.unit_val, ite_eq_left h, Wire.unitAt,
    Expr.eval, decide_eq_true_eq, ite_eq_right (Nat.ne_of_gt h), Int.sub_zero, Series.radix]

def extend (x : Bus P n j) (k : Nat) (h : j ≤ k := by decide) : Bus P n k :=
  ⟨signPad (work P n j) x.raw,
    (shallow_signPad _ x.shallow).mono (Nat.mul_le_mul_right _ h)⟩

theorem extend_val (ρ : Nat → Bool) (x : Bus P n j) (k : Nat) (h : j ≤ k) :
    (x.extend k h).value ρ = x.value ρ := sval_signPad ρ (mono P n h) _

private theorem fits (ρ : Nat → Bool) (x y : Bus P n k) :
    FitsSigned (work P n (k+1)) (x.value ρ + y.value ρ) ∧
    FitsSigned (work P n (k+1)) (x.value ρ - y.value ρ) := by
  have hx : FitsSigned (work P n k) (x.value ρ) := sval_fits ..
  have hy : FitsSigned (work P n k) (y.value ρ) := sval_fits ..
  have hw := mono P n (Nat.zero_le k)
  rw [base] at hw
  rw [next]
  generalize work P n k = w at hx hy hw ⊢
  cases w with
  | zero => omega
  | succ w =>
    rw [fitsSigned_succ] at hx hy
    rw [show 2*(w+1) = 2*w+1+1 by omega, fitsSigned_succ, fitsSigned_succ]
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show w+1 ≤ 2*w+1 by omega)
    rw [Nat.pow_succ 2 w] at h
    omega

def plus (x y : Bus P n k) (h : k < 8 := by decide) : Bus P n (k+1) :=
  ⟨Words.add (height P n) (signPad (work P n k) x.raw) (signPad (work P n k) y.raw), by
    rw [delay]
    exact Bits.plus_depth (room P n h) (shallow_signPad _ x.shallow) (shallow_signPad _ y.shallow)⟩

def minus (x y : Bus P n k) (_h : k < 8 := by decide) : Bus P n (k+1) :=
  ⟨Words.sub (height P n) (signPad (work P n k) x.raw) (signPad (work P n k) y.raw), by
    rw [delay]
    exact Bits.minus_depth _ (shallow_signPad _ x.shallow) (shallow_signPad _ y.shallow)⟩

theorem plus_val (ρ : Nat → Bool) (x y : Bus P n k) (h : k < 8) :
    (x.plus y h).value ρ = x.value ρ + y.value ρ := by
  simp only [plus, value]
  rw [sval_add ρ (room P n h)] <;>
    simp only [sval_signPad ρ (mono P n (Nat.le_succ k))]
  exact (fits ρ x y).1

theorem minus_val (ρ : Nat → Bool) (x y : Bus P n k) (h : k < 8) :
    (x.minus y h).value ρ = x.value ρ - y.value ρ := by
  simp only [minus, value]
  rw [sval_sub ρ (room P n h)] <;>
    simp only [sval_signPad ρ (mono P n (Nat.le_succ k))]
  exact (fits ρ x y).2

def times (x y : Bus P n k) (h : k < 8 := by decide) : Bus P n (k+1) :=
  ⟨sMulWord (height P n) (work P n k) x.raw y.raw, by
    rw [next, delay]
    have hw := room P n (k := k+1) h
    rw [next] at hw
    exact (shallow_sMulWord hw x.shallow y.shallow).mono (by unfold Bits.layer; omega)⟩

theorem times_val (ρ : Nat → Bool) (x y : Bus P n k) (h : k < 8) :
    (x.times y h).value ρ = x.value ρ * y.value ρ := by
  rw [value, next]
  exact sval_sMulWord ρ (by rw [← next]; exact room P n h) _ _

private def entries (x : Fin n → Bus P n k) (i : Nat) : Word :=
  if h : i < n then (x ⟨i,h⟩).raw else fun _ => .lit false

private theorem sum_width (P n k : Nat) : work P n k + rounds n ≤ work P n (k+1) := by
  have hw := mono P n (Nat.zero_le k)
  rw [base] at hw
  rw [next]; omega

def sum (x : Fin n → Bus P n k) (h : k < 8 := by decide) : Bus P n (k+1) :=
  ⟨signPad (work P n k + rounds n)
    (sSumWide (Words.add (height P n)) (rounds n) (work P n k) n (entries x)), by
    have hw := Nat.le_trans (sum_width P n k) (room P n h)
    have hx (i : Nat) (hi : i < n) : Shallow (work P n k) (entries x i) (latency P n k) := by
      rw [entries, dite_eq_left hi]; exact (x _).shallow
    have ht : rounds n ≤ height P n := (Series.rounds_spec ..).mpr
      (Nat.le_trans (Nat.le_add_left ..) (rounds_cover _))
    have := Nat.mul_le_mul_right (2*height P n+4) ht
    rw [delay]
    exact (shallow_signPad _ (shallow_sSumWide (Bits.addsDepth hw) hx)).mono
      (by unfold Bits.layer; omega)⟩

theorem sum_val (ρ : Nat → Bool) (x : Fin n → Bus P n k) (h : k < 8) :
    (sum x h).value ρ = total (fun i => (x i).value ρ) := by
  have hw := Nat.le_trans (sum_width P n k) (room P n h)
  simp only [value, sum, sval_signPad ρ (sum_width P n k),
    sval_sSumWide ρ (Bits.adds hw) (rounds_cover n), total]
  suffices ∀ m, m ≤ n → intSum m (fun i => sval ρ (work P n k) (entries x i)) =
      intSum m (fun i => if hi : i < n then (x ⟨i,hi⟩).value ρ else 0) from this n (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [intSum, intSum, ih (by omega), entries, dite_eq_left (show m < n from hm),
      dite_eq_left (show m < n from hm)]
    rfl

def le (x y : Bus P n k) : Expr := .not (slt (height P n) (work P n k) y.raw x.raw)

theorem le_val (ρ : Nat → Bool) (x y : Bus P n k) (h : k ≤ 8) :
    (x.le y).eval ρ = decide (x.value ρ ≤ y.value ρ) := by
  rw [le, Expr.eval, eval_slt ρ (room P n h)]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Int.not_lt]
  rfl

theorem le_depth (x y : Bus P n k) : (x.le y).depth ≤ latency P n (k+1) := by
  have := depth_slt (height P n) y.shallow x.shallow
  rw [le, Expr.depth, delay]
  unfold Bits.layer
  omega

#print axioms plus_val
#print axioms minus_val
#print axioms times_val
#print axioms sum_val
#print axioms le_val
#print axioms le_depth

end Bus
end CCV.MixedSchedule.Readout
