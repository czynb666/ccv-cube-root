import CCV.MixedCoefficients.System
import CCV.MixedClear.Base

namespace CCV.MixedCoefficients.Ports
open CCV.Sharing CCV.MixedSeries CCV.MixedBridge CCV.MixedClear CCV.SeriesDag
open CCV.Series (Signed isum)

variable {v : Trace} {ρ : Env} {s d B n N M D E : Nat} {a c : Port} {x y : Fraction}
  {u w z t : Bus} {r q m k : Int}

theorem signed (hu : U v ρ s d (B+2) u n) (hn : n ≤ 2^B) :
    Z v ρ s d (B+2) u (n : Int) := by
  obtain ⟨f,hf,h⟩ := hu
  refine ⟨f,hf,?_⟩
  have hw := (Words.fitsSigned_succ (B+1) _).mp (Words.sval_fits ρ (B+2) f)
  have hp := Nat.two_pow_pos B
  rcases Words.val_eq_sval ρ (B+2) f with he | he
  · omega
  · rw [Nat.pow_succ, Nat.pow_succ] at he
    rw [Nat.pow_succ] at hw
    omega

theorem unsigned (hu : Z v ρ s d n u (m : Int)) (hm : 0 ≤ m) : U v ρ s d n u m.natAbs := by
  obtain ⟨f,hf,h⟩ := hu
  refine ⟨f,hf,?_⟩
  have := Words.val_lt ρ n f
  rcases Words.val_eq_sval ρ n f with he | he <;> omega

/-- Positive reciprocal is a pair of aliases; no gates and no division. -/
def swap (a : Port) : Port := ⟨a.den, a.num⟩

theorem swap_spec (ha : Entry v ρ s d B a x) (hx : ShortEntry B x) (hp : 0 < x.num) :
    Entry v ρ s d B (swap a) (finv x) := by
  rw [finv, ite_eq_right (Int.ne_of_gt hp), ite_eq_right (Int.not_lt.mpr (Int.le_of_lt hp))]
  exact ⟨signed ha.den hx.2, unsigned ha.num (Int.le_of_lt hp), show 0 < x.num.natAbs by omega⟩

def pairB (num den : Build Bus) : Build Port :=
  seqB num fun x => seqB den fun y => pureB ⟨x,y⟩

theorem pair_spec {p q : Build Bus} (hp : 0 < x.den)
    (hnum : Spec v s p N (fun r => Z v ρ (s+N) (d+D) (B+2) r x.num))
    (hden : Spec v (s+N) q M (fun r => Z v ρ (s+N+M) (d+E) (B+2) r (x.den : Int))) :
    Spec v s (pairB p q) (N+M) (fun r => Entry v ρ (s+(N+M)) (d+(D+E)) B r x) := by
  rw [← Nat.add_assoc s]
  refine Spec.seq hnum fun r hr => Spec.seq (m := 0) hden fun t ht => ?_
  have hu := unsigned ht (Int.natCast_nonneg _)
  rw [Int.natAbs_natCast] at hu
  exact Spec.pure ⟨hr.mono (Nat.le_add_right _ _) (by omega), hu.mono (Nat.le_refl _) (by omega), hp⟩

def productB (B : Nat) (u w : Bus) := zdotB (B+2) 1 (fun _ => u) (fun _ => w)

theorem product_spec (hu : Z v ρ s d (B+2) u r) (hw : Z v ρ s d (B+2) w q)
    (h : Signed (B+2) (r*q)) :
    Spec v s (productB B u w) (zdotN (B+2) 1) (fun o =>
      Z v ρ (s+zdotN (B+2) 1) (d+zdotD (B+2) 1) (B+2) o (r*q)) := by
  have e : isum 1 (fun _ => r*q) = r*q := Int.zero_add _
  rw [← e] at h ⊢
  exact zdot_spec (Nat.succ_pos _) (fun _ _ => hu) (fun _ _ => hw) h

private def two {α : Type} (x y : α) (i : Nat) := if i = 0 then x else y

private theorem two_z (hu : Z v ρ s d B u r) (hw : Z v ρ s d B w q) (i : Nat) (_ : i < 2) :
    Z v ρ s d B (two u w i) (two r q i) := by unfold two; split <;> assumption

def crossB (B : Nat) (u w z t : Bus) := zdotB (B+2) 2 (two u z) (two w t)

theorem cross_spec (hu : Z v ρ s d (B+2) u r) (hw : Z v ρ s d (B+2) w q)
    (hz : Z v ρ s d (B+2) z m) (ht : Z v ρ s d (B+2) t k)
    (h : Signed (B+2) (r*q+m*k)) :
    Spec v s (crossB B u w z t) (zdotN (B+2) 2) (fun o =>
      Z v ρ (s+zdotN (B+2) 2) (d+zdotD (B+2) 2) (B+2) o (r*q+m*k)) := by
  have e : isum 2 (fun i => two r m i * two q k i) = r*q+m*k := by
    change 0 + r*q + m*k = _
    rw [Int.zero_add]
  rw [← e] at h ⊢
  exact zdot_spec (Nat.succ_pos _) (two_z hu hz) (two_z hw ht) h

def mulB (B : Nat) (a c : Port) := pairB (productB B a.num c.num) (productB B a.den c.den)
def mulN (B : Nat) := zdotN (B+2) 1 + zdotN (B+2) 1
def mulD (B : Nat) := zdotD (B+2) 1 + zdotD (B+2) 1

def plusB (B : Nat) (a c : Port) :=
  pairB (crossB B a.num c.den c.num a.den) (productB B a.den c.den)
def plusN (B : Nat) := zdotN (B+2) 2 + zdotN (B+2) 1
def plusD (B : Nat) := zdotD (B+2) 2 + zdotD (B+2) 1

@[simp] theorem mul_size (B : Nat) (a c : Port) (s : Nat) : (mulB B a c s).size = mulN B := by
  simp only [mulB, pairB, seqB, productB, zdotB, sDotWordB_size, pureB, Nat.add_zero]
  rfl

@[simp] theorem plus_size (B : Nat) (a c : Port) (s : Nat) : (plusB B a c s).size = plusN B := by
  simp only [plusB, pairB, seqB, productB, crossB, zdotB, sDotWordB_size, pureB, Nat.add_zero]
  rfl

private theorem den_spec (N : Nat) (hu : Z v ρ s d (B+2) u (x.den : Int))
    (hw : Z v ρ s d (B+2) w (y.den : Int)) (h : x.den * y.den ≤ 2^B) :
    Spec v (s+N) (productB B u w) (zdotN (B+2) 1) (fun o =>
      Z v ρ (s+N+zdotN (B+2) 1) (d+zdotD (B+2) 1) (B+2) o ((x.den * y.den : Nat) : Int)) := by
  have hz := MixedDag.port_signed (t := ((x.den * y.den : Nat) : Int))
    (by rw [Int.natAbs_natCast]; exact h : _ ≤ 2^B)
  rw [Int.natCast_mul] at hz ⊢
  exact product_spec (hu.mono (Nat.le_add_right _ _) (Nat.le_refl _))
    (hw.mono (Nat.le_add_right _ _) (Nat.le_refl _)) hz

theorem mul_spec (ha : Entry v ρ s d B a x) (hc : Entry v ρ s d B c y)
    (hx : ShortEntry B x) (hy : ShortEntry B y) (h : ShortEntry B (fmul x y)) :
    Spec v s (mulB B a c) (mulN B) (fun o => Entry v ρ (s+mulN B) (d+mulD B) B o (fmul x y)) :=
  pair_spec (Nat.mul_pos ha.pos hc.pos) (product_spec ha.num hc.num (MixedDag.port_signed h.1))
    (den_spec _ (signed ha.den hx.2) (signed hc.den hy.2) h.2)

theorem plus_spec (ha : Entry v ρ s d B a x) (hc : Entry v ρ s d B c y)
    (hx : ShortEntry B x) (hy : ShortEntry B y) (h : ShortEntry B (fadd x y)) :
    Spec v s (plusB B a c) (plusN B) (fun o => Entry v ρ (s+plusN B) (d+plusD B) B o (fadd x y)) := by
  have hu := signed ha.den hx.2
  have hw := signed hc.den hy.2
  exact pair_spec (Nat.mul_pos ha.pos hc.pos)
    (cross_spec ha.num hw hc.num hu (MixedDag.port_signed h.1)) (den_spec _ hu hw h.2)

#print axioms swap_spec
#print axioms mul_spec
#print axioms plus_spec

end CCV.MixedCoefficients.Ports
