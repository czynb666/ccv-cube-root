import CCV.IndexExpr.BoundsScale

namespace CCV.IndexExpr.Expr
open Registers

variable {v : Nat}

theorem Small.lt {e : Expr v} {n : Nat} {s : Bank v} {B : Nat} (h : e.Small n s B) :
    e.eval n s < B := by
  induction e with
  | lit | param | var => exact h
  | bin | sum => exact h.2.2
  | log | top => exact h.2
  | iteLt a b t f _ _ it iF =>
    rw [eval]
    split
    · exact it h.2.2.1
    · exact iF h.2.2.2

namespace Bounds

/-- A large temporary need not contribute to the size of a parent product. -/
structure Profile where
  out : Cap
  inner : Nat

def Profile.peak (p : Profile) : Nat := max p.out.degree p.inner

def extend (a : Cap) (ρ : Fin v → Cap) : Fin (v+1) → Cap := Fin.cases a.index ρ

/-- Each binder has its own bound. Older variables keep theirs, and a
    provably empty range charges no visits to its body. -/
def profile {v : Nat} (ρ : Fin v → Cap) : Expr v → Profile
  | .lit c => ⟨⟨c, 0⟩, 0⟩
  | .param => ⟨Cap.input 1, 0⟩
  | .var i => ⟨ρ i, 0⟩
  | .bin op a b =>
    let x := profile ρ a
    let y := profile ρ b
    ⟨Cap.bin op x.out y.out, max x.peak y.peak⟩
  | .log a =>
    let x := profile ρ a
    ⟨x.out.log, x.peak⟩
  | .top a =>
    let x := profile ρ a
    ⟨x.out.top, x.peak⟩
  | .iteLt a b t f =>
    let x := profile ρ t
    let y := profile ρ f
    ⟨x.out.join y.out, max (max (profile ρ a).peak (profile ρ b).peak) (max x.peak y.peak)⟩
  | .sum a body =>
    let x := profile ρ a
    let y := profile (extend x.out ρ) body
    ⟨x.out.mul y.out, max x.peak (if x.out.c = 0 then 0 else y.peak)⟩

private theorem extend_le {n i : Nat} {s : Bank v} {ρ : Fin v → Cap} {a : Cap}
    (hs : ∀ j, s j ≤ (ρ j).val n) (hi : i < a.val n) :
    ∀ j, push i s j ≤ (extend a ρ j).val n := by
  intro j
  cases j using Fin.cases with
  | zero => exact Cap.index_val hi
  | succ j => exact hs j

private theorem total_le {f : Nat → Nat} {m u : Nat} (hf : ∀ i, i < m → f i ≤ u) :
    total f m ≤ m * u := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [total, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => hf i (by omega))) (hf m (Nat.lt_succ_self m))

private theorem split_bound {n j k B : Nat} (h : (n+2)^(max j k) ≤ B) :
    (n+2)^j ≤ B ∧ (n+2)^k ≤ B :=
  ⟨Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)) h,
   Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)) h⟩

structure Sound (n : Nat) (s : Bank v) (e : Expr v) (p : Profile) : Prop where
  le : e.eval n s ≤ p.out.val n
  small : ∀ {B : Nat}, (n+2)^p.peak ≤ B → e.Small n s B

private theorem sound_of {n d : Nat} {s : Bank v} {e : Expr v} {a : Cap}
    (h : e.eval n s ≤ a.val n)
    (step : ∀ {B : Nat}, (n+2)^d ≤ B → e.eval n s < B → e.Small n s B) :
    Sound n s e ⟨a, d⟩ := by
  refine ⟨h, ?_⟩
  intro B hb
  obtain ⟨ha, hd⟩ := split_bound hb
  exact step hd (Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le (a.val_lt n) ha))

theorem sound (e : Expr v) (n : Nat) (s : Bank v) (ρ : Fin v → Cap)
    (hs : ∀ i, s i ≤ (ρ i).val n) : Sound n s e (profile ρ e) := by
  induction e <;> rw [profile]
  case lit c => exact sound_of (by simp [eval]) (fun _ h => h)
  case param => exact sound_of (by rw [eval, Cap.input_val, Nat.pow_one]; omega) (fun _ h => h)
  case var i => exact sound_of (hs i) (fun _ h => h)
  case bin op a b ia ib =>
    have ha := ia s ρ hs
    have hb := ib s ρ hs
    apply sound_of
    · exact Cap.bin_val op ha.le hb.le
    intro B h hlt
    obtain ⟨h₁, h₂⟩ := split_bound h
    exact ⟨ha.small h₁, hb.small h₂, hlt⟩
  case log a ia =>
    have ha := ia s ρ hs
    exact sound_of (Cap.log_val ha.le) (fun h hlt => ⟨ha.small h, hlt⟩)
  case top a ia =>
    have ha := ia s ρ hs
    exact sound_of (Cap.top_val ha.le) (fun h hlt => ⟨ha.small h, hlt⟩)
  case iteLt a b t f ia ib it iF =>
    have ht := it s ρ hs
    have hf := iF s ρ hs
    apply sound_of
    · rw [eval]
      apply Nat.le_trans _ (Cap.join_val _ _ _)
      split
      · exact Nat.le_trans ht.le (Nat.le_max_left _ _)
      · exact Nat.le_trans hf.le (Nat.le_max_right _ _)
    · intro B h _
      obtain ⟨hc, hr⟩ := split_bound h
      obtain ⟨h₁, h₂⟩ := split_bound hc
      obtain ⟨h₃, h₄⟩ := split_bound hr
      exact ⟨(ia s ρ hs).small h₁, (ib s ρ hs).small h₂, ht.small h₃, hf.small h₄⟩
  case sum a body ia ib =>
    have ha := ia s ρ hs
    have visit (i : Nat) (hi : i < a.eval n s) :=
      ib (push i s) (extend (profile ρ a).out ρ) (extend_le hs (Nat.lt_of_lt_of_le hi ha.le))
    apply sound_of
    · rw [eval]
      apply Nat.le_trans _ (Cap.mul_val _ _ _)
      apply Nat.le_trans _ (Nat.mul_le_mul_right _ ha.le)
      exact total_le (fun i hi => (visit i hi).le)
    · intro B h hlt
      obtain ⟨hx, hy⟩ := split_bound h
      refine ⟨ha.small hx, fun i hi => (visit i hi).small ?_, hlt⟩
      have hc : (profile ρ a).out.c ≠ 0 := by
        intro hz
        have := Nat.lt_of_lt_of_le hi ha.le
        simp [Cap.val, hz] at this
      rwa [ite_eq_right hc] at hy

end Bounds

/-- Exponent for all results, tests, loop bounds and visited summands. -/
def degree (k : Nat) (e : Expr v) : Nat :=
  (Bounds.profile (fun _ => Bounds.Cap.input k) e).peak

theorem small_of_bound (e : Expr v) (k n : Nat) (s : Bank v)
    (hs : ∀ i, s i < (n+2)^k) {B : Nat} (h : (n+2)^(e.degree k) ≤ B) : e.Small n s B := by
  apply (Bounds.sound e n s (fun _ => Bounds.Cap.input k) ?_).small h
  intro i
  rw [Bounds.Cap.input_val]
  have := hs i
  omega

-- Two nested indices have degree three, but the free variable keeps degree one.
example : (sum (param.powC 3) (sum (.var 0) (.var 2)) : Expr 1).degree 1 = 7 := rfl
example : (sum 0 1024 : Expr 0).degree 0 = 0 := rfl
example : (iteLt 0 1 0 1024 : Expr 0).degree 0 = 11 := rfl
example : (top 0 : Expr 0).degree 0 = 1 := rfl
example : ((2 : Expr 0).powC 53).degree 0 = 54 := by decide +kernel

#print axioms Small.lt
#print axioms Bounds.sound
#print axioms small_of_bound

end CCV.IndexExpr.Expr
