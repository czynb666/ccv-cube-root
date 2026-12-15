import CCV.IndexExpr.Compile

namespace CCV.TreeCursor.Sim
open Registers Replay IndexExpr

variable {v d n w : Nat}

private def peak (a : Fin v → Nat) : Nat := (List.ofFn a).foldr max 0

private theorem le_peak (a : Fin v → Nat) (i : Fin v) : a i ≤ peak a := by
  induction v with
  | zero => exact i.elim0
  | succ v ih =>
    rw [peak, List.ofFn_succ, List.foldr_cons]
    cases i using Fin.cases with
    | zero => exact Nat.le_max_left ..
    | succ i => exact Nat.le_trans (ih (fun j => a j.succ) i) (Nat.le_max_right ..)

/-- Result `i` starts at `v+i`. Its scratch may occupy later result cells. -/
def room (f : Fin v → Expr v) : Nat :=
  max (v+v) (peak fun i => v + i.val + (f i).extra + 1)

def degree (f : Fin v → Expr v) (r : Nat) : Nat := peak fun i => (f i).degree r

theorem two_banks (f : Fin v → Expr v) : v+v ≤ room f := Nat.le_max_left ..

theorem extra_lt (f : Fin v → Expr v) (i : Fin v) : v + i.val + (f i).extra < room f :=
  Nat.le_trans (le_peak (fun j => v + j.val + (f j).extra + 1) i) (Nat.le_max_right ..)

theorem degree_le (f : Fin v → Expr v) (r : Nat) (i : Fin v) : (f i).degree r ≤ degree f r :=
  le_peak (fun j => (f j).degree r) i

private def pass (p : Fin v → Stmt d) : Stmt d := (List.ofFn p).foldr Stmt.seq .skip

/-- Each step preserves the source invariant and the destinations to its left. -/
private theorem pass_runs (p : Fin v → Stmt d) (dst : Fin v → Fin d) (y : Bank v)
    (P : Bank d → Prop) {s : Bank d} (hs : P s)
    (step : ∀ i u, P u → ∃ t, Runs n w (p i) u t ∧ P t ∧ t (dst i) = y i ∧
      ∀ j, j < i → t (dst j) = u (dst j)) :
    ∃ t, Runs n w (pass p) s t ∧ P t ∧ ∀ i, t (dst i) = y i := by
  induction v generalizing P s with
  | zero => exact ⟨s, .skip, hs, fun i => i.elim0⟩
  | succ v ih =>
    rw [pass, List.ofFn_succ, List.foldr_cons]
    obtain ⟨u, hu, pu, eu, _⟩ := step 0 s hs
    obtain ⟨t, ht, ⟨pt, et⟩, tail⟩ := ih (fun i => p i.succ) (fun i => dst i.succ)
      (fun i => y i.succ) (fun z => P z ∧ z (dst 0) = y 0) (s := u) ⟨pu, eu⟩ (by
        intro i z hz
        obtain ⟨a, ha, pa, ea, keep⟩ := step i.succ z hz.1
        exact ⟨a, ha, ⟨pa, (keep 0 (Nat.succ_pos i.val)).trans hz.2⟩, ea,
          fun j hj => keep j.succ (Nat.succ_lt_succ hj)⟩)
    refine ⟨t, .seq hu ht, pt, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact et
    | succ i => exact tail i

private def high (h : v+v ≤ d) (i : Fin v) : Fin d := ⟨v + i.val, by omega⟩

/-- Two static passes. The short-bank case is excluded by `two_banks`. -/
def code (f : Fin v → Expr v) {d : Nat} (hd : v ≤ d) : Stmt d :=
  if h : v+v ≤ d then
    .seq (pass fun i => (f i).code (Fin.castLE hd) (high h i))
      (pass fun i => .set (Fin.castLE hd i) (.reg (high h i)))
  else .skip

theorem runs_of_small (f : Fin v → Expr v) (hd : v ≤ d) {x : Bank v} {s : Bank d}
    (hr : room f ≤ d) (hw : 1 < 2^w) (hf : ∀ i, (f i).Small n x (2^w))
    (hs : ∀ i, s (Fin.castLE hd i) = x i) :
    ∃ t, Runs n w (code f hd) s t ∧ ∀ i, t (Fin.castLE hd i) = (f i).eval n x := by
  have h := Nat.le_trans (two_banks f) hr
  rw [code, dite_eq_left h]
  let y : Bank v := fun i => (f i).eval n x
  have sep (i j : Fin v) : Fin.castLE hd i < high h j := by
    change i.val < v + j.val
    omega
  obtain ⟨u, hu, _, eu⟩ := pass_runs (n := n) (w := w)
    (fun i => (f i).code (Fin.castLE hd) (high h i)) (high h) y
    (fun z => ∀ i, z (Fin.castLE hd i) = x i) (s := s) hs (by
      intro i z hz
      obtain ⟨a, ha, ea, keep⟩ := Expr.correct hw (hf i) (Fin.castLE hd) (high h i) z
        (Nat.lt_of_lt_of_le (extra_lt f i) hr) (fun j => ⟨sep j i, hz j⟩)
      exact ⟨a, ha, fun j => (keep _ (sep j i)).trans (hz j), ea,
        fun j hj => keep _ (Nat.add_lt_add_left hj v)⟩)
  obtain ⟨t, ht, _, et⟩ := pass_runs (n := n) (w := w)
    (fun i => .set (Fin.castLE hd i) (.reg (high h i))) (Fin.castLE hd) y
    (fun z => ∀ i, z (high h i) = y i) (s := u) eu (by
      intro i z hz
      have fit : z (high h i) < 2^w := by rw [hz]; exact (hf i).lt
      refine ⟨_, Runs.set (x := .reg (high h i)) _ fit, ?_, (put_at ..).trans (hz i), ?_⟩
      · intro j
        exact (put_away (Fin.ne_of_lt (sep i j)).symm ..).trans (hz j)
      · intro j hj
        exact put_away (Fin.ne_of_lt (show Fin.castLE hd j < Fin.castLE hd i from hj)) ..)
  exact ⟨t, .seq hu ht, et⟩

/-- The program reads a single old vector, even when coordinates depend on
    one another cyclically. No bound or initialization is needed above it. -/
theorem runs (f : Fin v → Expr v) {d n k : Nat} (hd : v ≤ d) (r : Nat)
    {x : Bank v} {s : Bank d} (hr : room f ≤ d) (hk : 0 < k) (hf : degree f r ≤ k)
    (hx : ∀ i, x i < (n+2)^r) (hs : ∀ i, s (Fin.castLE hd i) = x i) :
    ∃ t, Runs n (k * sizeBits n) (code f hd) s t ∧
      ∀ i, t (Fin.castLE hd i) = (f i).eval n x :=
  runs_of_small f hd hr (Expr.one_fits n hk) (fun i =>
    (f i).small_of_bound r n x hx (Expr.fit_degree n (Nat.le_trans (degree_le f r i) hf))) hs

#print axioms two_banks
#print axioms extra_lt
#print axioms degree_le
#print axioms runs_of_small
#print axioms runs

end CCV.TreeCursor.Sim
