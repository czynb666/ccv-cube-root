import CCV.Registers.Language
import CCV.Replay.GenExample
import CCV.Series.Dense

namespace CCV.Registers.Tree

open CCV.Replay

/-- Pad to the first power of two covering `n`, including one leaf for `n = 0`. -/
def height (n : Nat) := Series.rounds n
def root (n : Nat) := GenExample.root (height n)
def neutral (n : Nat) := decide (height n % 2 = 1)

/-- The complete tree of `GenExample`, but padding is internal and never read
    from the input tape. The operation changes with the parity of the height. -/
def family (n : Nat) : Dag where
  size := 2 * 2^height n - 1
  inputs := n
  gate i := if i < 2^height n then
      (if i < n then .inp i else .lit (neutral n))
    else .bin (GenExample.op (height n)) (2 * (i - 2^height n)) (2 * (i - 2^height n) + 1)
  wf := by
    intro i hi
    split
    · split <;> simp only [Gate.Valid] <;> assumption
    · simp only [Gate.Valid]
      omega

theorem leaf_gate (n i : Nat) (hi : i < 2^height n) :
    (family n).gate i = (if i < n then .inp i else .lit (neutral n)) := by
  simp only [family, ite_eq_left hi]

theorem bin_gate (n i : Nat) (hi : 2^height n ≤ i) :
    (family n).gate i = .bin (GenExample.op (height n))
      (2 * (i - 2^height n)) (2 * (i - 2^height n) + 1) := by
  simp only [family, ite_eq_right (Nat.not_lt.mpr hi)]

def k : Nat := 2
abbrev d : Nat := 3
def j : Fin d := 0
private def span : Fin d := 1
private def parity : Fin d := 2

theorem k_pos : 0 < k := by decide

theorem height_le (n : Nat) : height n ≤ sizeBits n :=
  (Series.rounds_spec n _).mpr (Nat.le_trans (by omega : n ≤ n+2)
    (Nat.le_of_lt Nat.lt_log2_self))

theorem leaves (n : Nat) : n ≤ 2^height n ∧ 2^height n ≤ 2*n+1 := by
  refine ⟨Series.rounds_cover n, ?_⟩
  cases n with
  | zero => decide
  | succ n => exact Nat.le_succ_of_le (Nat.le_of_lt (Series.rounds_upper (Nat.succ_pos n)))

theorem gates (n : Nat) : (family n).size ≤ (n+2)^k := by
  have bound : 2^height n ≤ 2*n+1 := (leaves n).2
  change 2 * 2^height n - 1 ≤ (n+2)^2
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add n]
  omega

theorem inputs (n : Nat) : (family n).inputs ≤ (n+2)^k := by
  apply Nat.le_trans (leaves n).1
  apply Nat.le_trans _ (gates n)
  change 2^height n ≤ 2 * 2^height n - 1
  have := Nat.two_pow_pos (height n)
  omega

/-- The loop keeps the leaf count and the parity of its exponent, not the exponent. -/
private def toggle : Stmt d :=
  .branch .zero (.reg parity) (.set parity .zero) (.inc parity)

private def grow : Stmt d :=
  .loop (.reg span) .param (.seq (.add span (.reg span) (.reg span) false) toggle)

private def source : Query d :=
  .branch (.reg j) .param (.inp j) (.branch .zero (.reg parity) (.lit true) (.lit false))

/-- Reuse the two address registers for the left and right parents. -/
private def parents : Query d :=
  .pre (.sub j (.reg j) (.reg span) false) <|
  .pre (.add j (.reg j) (.reg j) false) <|
  .pre (.add span (.reg j) .zero true) <|
  .branch .zero (.reg parity) (.bin .and j span) (.bin .or j span)

def a : Query d :=
  .pre (.seq (.inc span) grow) (.branch (.reg j) (.reg span) source parents)

private def regs (i m b : Nat) : Bank d := put (put (start j i) span m) parity b

private theorem regs_ext {s t : Bank d} (hj : s j = t j) (hm : s span = t span)
    (hb : s parity = t parity) : s = t := by
  funext r
  have h : ∀ u : Fin d, u = j ∨ u = span ∨ u = parity := by decide
  rcases h r with rfl | rfl | rfl
  · exact hj
  · exact hm
  · exact hb

private theorem write_span (i m b v : Nat) : put (regs i m b) span v = regs i v b :=
  regs_ext rfl rfl rfl

private theorem write_parity (i m b v : Nat) : put (regs i m b) parity v = regs i m v :=
  regs_ext rfl rfl rfl

private theorem toggle_runs {n w : Nat} (i m h : Nat) (hw : 1 < 2^w) :
    Runs n w toggle (regs i m (h%2)) (regs i m ((h+1)%2)) := by
  by_cases he : h%2 = 0
  · rw [he, show (h+1)%2 = 1 by omega, ← write_parity i m 0 1]
    exact .no (Nat.le_refl 0) (.add hw)
  · rw [show h%2 = 1 by omega, show (h+1)%2 = 0 by omega, ← write_parity i m 1 0]
    exact .yes Nat.zero_lt_one (.add (Nat.two_pow_pos w))

private theorem grow_runs {n w : Nat} (i h r : Nat) (hr : h+r = height n)
    (hw : 2^height n < 2^w) :
    Runs n w grow (regs i (2^h) (h%2)) (regs i (2^height n) (height n%2)) := by
  induction r generalizing h with
  | zero =>
    rw [show h = height n by omega]
    exact .stop (Series.rounds_cover n)
  | succ r ih =>
    have test : 2^h < n := by
      apply Nat.lt_of_not_ge
      intro hn
      have : height n ≤ h := (Series.rounds_spec n h).mpr hn
      omega
    have fit := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show h+1 ≤ height n by omega)) hw
    have pos := Nat.two_pow_pos (height n)
    refine .more test (.seq (t := regs i (2^(h+1)) (h%2)) ?_
      (toggle_runs i _ h (by omega))) (ih (h+1) (by omega))
    rw [← write_span i (2^h) (h%2) (2^(h+1)), Nat.pow_succ, Nat.mul_two]
    rw [Nat.pow_succ, Nat.mul_two] at fit
    exact .add fit

private theorem parents_yield {n w : Nat} (i h : Nat) (lo : 2^h ≤ i) (hi : i < 2 * 2^h - 1)
    (hw : i < 2^w) :
    Yields n w parents (regs i (2^h) (h%2))
      (.bin (GenExample.op h) (2 * (i - 2^h)) (2 * (i - 2^h) + 1)) := by
  refine .pre .sub (.pre (.add ?_) (.pre (.add ?_) ?_))
  · change i - 2^h + (i - 2^h) < 2^w
    omega
  · change i - 2^h + (i - 2^h) + 1 < 2^w
    omega
  · rw [Nat.two_mul]
    by_cases odd : h%2 = 1
    · rw [GenExample.op, ite_eq_left (decide_eq_true odd)]
      exact .yes (show 0 < h%2 by omega) .bin
    · rw [GenExample.op, ite_eq_right (by simpa using odd)]
      exact .no (show h%2 ≤ 0 by omega) .bin

theorem query (n i : Nat) (hi : i < (family n).size) :
    Yields n (k * sizeBits n) a (start j i) ((family n).gate i) := by
  have cap := Nat.le_trans (gates n) (polynomial_fit n k)
  have hw := Nat.lt_of_lt_of_le hi cap
  have full : 2^height n < 2^(k * sizeBits n) := by
    apply Nat.pow_lt_pow_right (by decide)
    have := height_le n
    have : 0 < sizeBits n := Nat.succ_pos _
    unfold k
    omega
  have init : Runs n (k * sizeBits n) (.inc span) (start j i) (regs i 1 0) := by
    rw [← show put (start j i) span 1 = regs i 1 0 from regs_ext rfl rfl rfl]
    exact .add (Nat.lt_of_le_of_lt (Nat.two_pow_pos _) full)
  refine .pre (.seq init (grow_runs i 0 (height n) (Nat.zero_add _) full)) ?_
  by_cases test : i < 2^height n
  · rw [leaf_gate n i test]
    refine .yes test ?_
    split
    · rename_i valid
      exact .yes valid .inp
    · rename_i pad
      refine .no (Nat.le_of_not_gt pad) ?_
      by_cases odd : height n % 2 = 1
      · rw [neutral, decide_eq_true odd]
        exact .yes (show 0 < height n % 2 by omega) .lit
      · rw [neutral, decide_eq_false odd]
        exact .no (show height n % 2 ≤ 0 by omega) .lit
  · have lo := Nat.le_of_not_gt test
    rw [bin_gate n i lo]
    exact .no lo (parents_yield i (height n) lo hi hw)

private theorem child_level (p q : Nat) (hp : 0 < p) (lo : 2*p ≤ q) (hi : q ≤ 2*p+1) :
    q.log2 = p.log2 + 1 := by
  have hq : q ≠ 0 := by omega
  have lower := Nat.log2_self_le (Nat.ne_of_gt hp)
  have upper := Nat.lt_log2_self (n := p)
  have a := (Nat.le_log2 hq).mpr (show 2^(p.log2+1) ≤ q by rw [Nat.pow_succ]; omega)
  have b := (Nat.log2_lt hq).mpr (show q < 2^(p.log2+1+1) by rw [Nat.pow_succ]; omega)
  omega

/-- Reverse numbering starts at one at the root. The children of `p` in this
    numbering are `2*p+1` and `2*p`, so both are exactly one level lower. -/
theorem depth (n i : Nat) (hi : i < (family n).size) :
    (family n).depth i = height n - ((family n).size - i).log2 := by
  let m := 2^height n
  let s := 2*m - 1
  change i < s at hi
  change (family n).depth i = height n - (s-i).log2
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have shape : s = 2*m - 1 := rfl
    by_cases leaf : i < m
    · have lev : height n ≤ (s-i).log2 :=
        (Nat.le_log2 (by omega)).mpr (show m ≤ s-i by omega)
      rw [(family n).depth_eq hi, leaf_gate n i leaf, Nat.sub_eq_zero_of_le lev]
      split <;> rfl
    · let l := 2*(i-m)
      have hg : (family n).gate i = .bin (GenExample.op (height n)) l (l+1) :=
        bin_gate n i (Nat.le_of_not_gt leaf)
      obtain ⟨hl, hr⟩ := (family n).bin_lt hi hg
      have lev : (s-i).log2 < height n :=
        (Nat.log2_lt (by omega)).mpr (show s-i < m by omega)
      have left := child_level (s-i) (s-l) (by omega) (by unfold l; omega) (by unfold l; omega)
      have right := child_level (s-i) (s-(l+1)) (by omega) (by unfold l; omega) (by unfold l; omega)
      rw [(family n).depth_bin hi hg, ih l hl (by omega), ih (l+1) hr (by omega),
        left, right, Nat.max_self]
      omega

theorem depth_le (n i : Nat) (hi : i < (family n).size) : (family n).depth i ≤ height n := by
  rw [depth n i hi]
  exact Nat.sub_le _ _

theorem root_lt (n : Nat) : root n < (family n).size := GenExample.root_lt (height n)

theorem root_depth (n : Nat) : (family n).depth (root n) = height n := by
  have last : (family n).size - root n = 1 := by
    have := Nat.two_pow_pos (height n)
    simp only [family, root, GenExample.root]
    omega
  rw [depth n _ (root_lt n), last, show (1 : Nat).log2 = 0 by decide, Nat.sub_zero]

theorem root_depth_pow (h : Nat) : (family (2^h)).depth (root (2^h)) = h := by
  rw [root_depth]
  refine Nat.le_antisymm ((Series.rounds_spec _ _).mpr (Nat.le_refl _)) ?_
  apply Nat.le_of_not_gt
  intro lt
  exact Nat.not_lt_of_ge (Series.rounds_cover (2^h)) (Nat.pow_lt_pow_right (by decide) lt)

private def padded (n : Nat) (x : List Bool) :=
  List.ofFn fun i : Fin (2^height n) => if i.val < n then x[i.val]?.getD false else neutral n

private theorem padded_get (n : Nat) (x : List Bool) (i : Nat) (hi : i < 2^height n) :
    (padded n x)[i]?.getD false = if i < n then x[i]?.getD false else neutral n := by
  unfold padded
  rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_ofFn]
  rfl

private theorem eval_padded (n : Nat) (x : List Bool) (i : Nat) (hi : i < (family n).size) :
    (family n).eval x i = (GenExample.tree (height n)).eval (padded n x) i := by
  refine (GenExample.tree (height n)).eval_unique (padded n x) ((family n).eval x) ?_ hi
  intro t ht
  rw [(family n).eval_eq x ht]
  by_cases leaf : t < 2^height n
  · rw [leaf_gate n t leaf]
    by_cases data : t < n <;> simp [GenExample.tree, leaf, data, Gate.fold, padded_get n x t leaf]
  · rw [bin_gate n t (Nat.le_of_not_gt leaf)]
    simp only [GenExample.tree, ite_eq_right leaf, Gate.fold]

/-- Even heights compute OR, odd heights AND. Only the `n` data bits participate. -/
theorem root_hit (n : Nat) (x : List Bool) :
    let v := !(neutral n)
    (family n).eval x (root n) = v ↔ ∃ i, i < n ∧ x[i]?.getD false = v := by
  intro v
  rw [eval_padded n x _ (root_lt n)]
  refine (GenExample.root_hit (height n) (padded n x)).trans ?_
  constructor
  · rintro ⟨i, hi, hit⟩
    rw [padded_get n x i hi] at hit
    by_cases h : i < n
    · rw [ite_eq_left h] at hit
      exact ⟨i, h, hit⟩
    · rw [ite_eq_right h] at hit
      have impossible : neutral n = !(neutral n) := hit
      cases e : neutral n <;> rw [e] at impossible <;> contradiction
  · rintro ⟨i, hi, hit⟩
    have le := Nat.lt_of_lt_of_le hi (leaves n).1
    refine ⟨i, le, ?_⟩
    rw [padded_get n x i le, ite_eq_left hi]
    exact hit

#print axioms k_pos
#print axioms height_le
#print axioms leaves
#print axioms gates
#print axioms inputs
#print axioms query
#print axioms depth
#print axioms depth_le
#print axioms root_lt
#print axioms root_depth
#print axioms root_depth_pow
#print axioms root_hit

end CCV.Registers.Tree
