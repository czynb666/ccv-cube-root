import CCV.IndexExpr.Syntax

namespace CCV.IndexExpr
open Registers

variable {d n w : Nat}

namespace Log

/-- With `p = 2^b`, keep `a = p-1` and `c = x-p`. Thus the strict test
    `a < c` checks whether doubling is safe without first forming `2*p`. -/
private def seed (j a b c : Fin d) : Stmt d :=
  .seq (.sub c (.reg j) .zero true) (.seq (.set a .zero) (.set b .zero))

private def advance (a b c : Fin d) : Stmt d :=
  .seq (.sub c (.reg c) (.reg a) true)
    (.seq (.add a (.reg a) (.reg a) true) (.inc b))

private def scan (j a b c : Fin d) : Stmt d :=
  .seq (seed j a b c) (.loop (.reg a) (.reg c) (advance a b c))

private theorem guard_iff {x p k r : Nat} (hp : p + 1 = 2^k) (hr : r = x - (p+1)) :
    p < r ↔ k < x.log2 := by
  by_cases hz : x = 0
  · subst x
    simp [hr, show (0 : Nat).log2 = 0 by decide]
  change p < r ↔ k+1 ≤ x.log2
  rw [Nat.le_log2 hz, Nat.pow_succ, ← hp]
  omega

private theorem advance_runs {a b c : Fin d} {u : Bank d} (hab : a < b) (hbc : b < c)
    (ha : u a + u a + 1 < 2^w) (hb : u b + 1 < 2^w) :
    Runs n w (advance a b c) u
      (put (put (put u c (u c - (u a+1))) a (u a + u a + 1)) b (u b+1)) := by
  let v := put u c (u c - (u a+1))
  have va : v a = u a := put_away (by omega) _ _
  have add : Runs n w (.add a (.reg a) (.reg a) true) v (put v a (v a + v a + 1)) :=
    .add (show v a + v a + 1 < 2^w by rwa [va])
  rw [va] at add
  let z := put v a (u a + u a + 1)
  have zb : z b = u b := by
    simp only [z, v, put_away (by omega : b ≠ a), put_away (by omega : b ≠ c)]
  have inc := Runs.inc (n := n) (s := z) (j := b) (show z b + 1 < 2^w by rwa [zb])
  rw [zb] at inc
  exact .seq .sub (.seq add inc)

private theorem scan_runs {j a b c : Fin d} {s : Bank d}
    (hja : j < a) (hab : a < b) (hbc : b < c) (hx : s j < 2^w) :
    ∃ t, Runs n w (scan j a b c) s t ∧ t a + 1 = 2 ^ (s j).log2 ∧
      t b = (s j).log2 ∧ ∀ i, i < j → t i = s i := by
  let P (u : Bank d) := u a + 1 = 2 ^ (u b) ∧ u c = s j - (u a+1) ∧
    u b ≤ (s j).log2 ∧ ∀ i, i < j → u i = s i
  have write {u : Bank d} {p k r : Nat} (hp : p + 1 = 2^k) (hr : r = s j - (p+1))
      (hk : k ≤ (s j).log2) (hu : ∀ i, i < j → u i = s i) :
      P (put (put (put u c r) a p) b k) := by
    simp only [P, put_away (by omega : a ≠ b), put_away (by omega : c ≠ b),
      put_away (by omega : c ≠ a), put_at]
    refine ⟨hp, hr, hk, ?_⟩
    intro i hi
    rw [put_away (by omega : i ≠ b), put_away (by omega : i ≠ a),
      put_away (by omega : i ≠ c), hu i hi]
  let init := put (put (put s c (s j - 1)) a 0) b 0
  have start : Runs n w (seed j a b c) s init :=
    .seq .sub (.seq (.add (Nat.two_pow_pos w)) (.add (Nat.two_pow_pos w)))
  have base : P init := write rfl rfl (Nat.zero_le _) (fun _ _ => rfl)
  let rank (u : Bank d) := (s j).log2 - u b
  have step (u : Bank d) (hu : P u) (test : u a < u c) :
      ∃ v, Runs n w (advance a b c) u v ∧ P v ∧ rank v < rank u := by
    obtain ⟨hp, hr, _, low⟩ := hu
    have hk : u b + 1 ≤ (s j).log2 := (guard_iff hp hr).mp test
    have dbl : u a + u a + 1 + 1 = 2^(u b + 1) := by
      rw [Nat.pow_succ, ← hp]
      omega
    have fit : 2^(u b + 1) < 2^w := by omega
    have hb : u b + 1 < 2^w := Nat.lt_trans Nat.lt_two_pow_self fit
    refine ⟨_, advance_runs hab hbc (by omega : u a + u a + 1 < 2^w) hb,
      write dbl (by omega) hk low, ?_⟩
    simp only [rank, put_at]
    omega
  obtain ⟨t, run, ⟨hp, hr, hk, low⟩, stop⟩ := Runs.variant (n := n) (w := w)
    (x := .reg a) (y := .reg c) (a := advance a b c) P rank base step
  have eq := Nat.le_antisymm hk (Nat.le_of_not_lt fun h =>
    Nat.not_lt_of_ge stop ((guard_iff hp hr).mpr h))
  exact ⟨t, .seq start run, by rwa [← eq], eq, low⟩

end Log

/-- Write the binary logarithm or its power of two back to `j`. At zero the
    loop does not run and the results are respectively zero and one. -/
def logCode (top : Bool) (j a b c : Fin d) : Stmt d :=
  .seq (Log.scan j a b c) (if top then .add j (.reg a) .zero true else .set j (.reg b))

theorem logCode_runs (top : Bool) {j a b c : Fin d} {s : Bank d}
    (hja : j < a) (hab : a < b) (hbc : b < c)
    (hw : 1 < 2^w) (hx : s j < 2^w) :
    ∃ t, Runs n w (logCode top j a b c) s t ∧
      t j = (if top then 2 ^ (s j).log2 else (s j).log2) ∧ ∀ i, i < j → t i = s i := by
  obtain ⟨t, run, hp, hk, low⟩ := Log.scan_runs (n := n) hja hab hbc hx
  have fit : 2 ^ (s j).log2 < 2^w := by
    by_cases hz : s j = 0
    · rw [hz, show (0 : Nat).log2 = 0 by decide, Nat.pow_zero]
      exact hw
    exact Nat.lt_of_le_of_lt (Nat.log2_self_le hz) hx
  have keep (x : Nat) (i : Fin d) (hi : i < j) : put t j x i = s i :=
    (put_away (by omega : i ≠ j) _ _).trans (low i hi)
  cases top with
  | false =>
    have hb : t b < 2^w := by rw [hk]; exact Nat.lt_trans Nat.lt_two_pow_self fit
    exact ⟨put t j (t b), .seq run (.add hb), (put_at ..).trans hk, keep _⟩
  | true =>
    have ha : t a + 1 < 2^w := by rwa [hp]
    exact ⟨put t j (t a + 1), .seq run (.add ha), (put_at ..).trans hp, keep _⟩

/-- Zero is the only input fitting zero bits. Only the logarithm can be written. -/
theorem Log.zero_width (top : Bool) {j a b c : Fin d} {s : Bank d}
    (hja : j < a) (hab : a < b) (hbc : b < c) (hx : s j = 0) :
    (∃ t, Runs n 0 (logCode top j a b c) s t) ↔ top = false := by
  constructor
  · rintro ⟨t, run⟩
    cases top with
    | false => rfl
    | true =>
      cases run with
      | seq _ out =>
        cases out with
        | add h =>
          change _ + 1 < 1 at h
          omega
  · intro ht
    subst top
    obtain ⟨t, run, _, hk, _⟩ := Log.scan_runs (n := n) (w := 0) (s := s)
      hja hab hbc (by simp [hx])
    have hb : t b < 2^0 := by rw [hk, hx]; decide
    exact ⟨put t j (t b), .seq run (.add hb)⟩

#print axioms logCode_runs
#print axioms Log.zero_width

end CCV.IndexExpr
