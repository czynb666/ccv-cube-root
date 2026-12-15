import CCV.Encoding.ExtraNamed
import CCV.Encoding.Counter
import CCV.Encoding.TreeFold

namespace CCV.Encoding.Extra.Named

open Words

variable {m w n k : Nat}

def col (m w n i : Nat) : Word := fieldWord m (size m w n) i
def lhs (m w n j : Nat) := col m w n (left w j)
def rhs (m w n j : Nat) := col m w n (right w n j)

theorem col_depth (m w n i : Nat) : Shallow (size m w n) (col m w n i) 0 :=
  fun _ _ => Nat.le_refl 0

theorem binary_depth (a k : Nat) : Shallow k (binary a) 0 := fun _ _ => Nat.le_refl 0

def same (k : Nat) (u v : Word) : Expr := .and (ule k k u v) (ule k k v u)

theorem eval_same (ρ : Nat → Bool) (k : Nat) (u v : Word) :
    (same k u v).eval ρ = true ↔ val ρ k u = val ρ k v := by
  have hw : k ≤ 2^k := Nat.le_of_lt Nat.lt_two_pow_self
  simp only [same, Expr.eval, Bool.and_eq_true, eval_ule ρ hw, decide_eq_true_eq]
  omega

theorem depth_same {u v : Word} (hu : Shallow k u 0) (hv : Shallow k v 0) :
    (same k u v).depth ≤ 2*k+5 := by
  have := depth_ule k hu hv
  have := depth_ule k hv hu
  simp only [same, Expr.depth]
  omega

def active (m w n j : Nat) : Expr := .not (same (size m w n) (lhs m w n j) (rhs m w n j))

theorem eval_active (b : Data m w n) (j : Nat) :
    (active m w n j).eval b.env = (b.field (left w j) != b.field (right w n j)) := by
  apply Bool.eq_iff_iff.mpr
  simp [active, Expr.eval, ← Bool.not_eq_true, eval_same, lhs, rhs, col, Tape.field]

theorem depth_active (m w n j : Nat) : (active m w n j).depth ≤ 2 * size m w n + 6 :=
  Nat.succ_le_succ (depth_same (col_depth m w n _) (col_depth m w n _))

theorem ones_active (b : Data m w n) (t : Nat) :
    Counter.ones b.env t (active m w n) = charge b t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Counter.ones, ih, eval_active]; rfl

def below (m w n i a : Nat) := ult (size m w n) (size m w n) (col m w n i) (binary a)

theorem eval_below (b : Data m w n) (i : Nat) {a : Nat} (ha : a ≤ m + w + n) :
    (below m w n i a).eval b.env = true ↔ b.field i < a := by
  have hw : size m w n ≤ 2 ^ size m w n := Nat.le_of_lt Nat.lt_two_pow_self
  have hc : a < 2 ^ size m w n := fits ha
  rw [below, eval_ult _ hw, val_binary _ hc, decide_eq_true_eq]
  rfl

theorem depth_below (m w n i a : Nat) : (below m w n i a).depth ≤ 2 * size m w n + 5 := by
  simpa [below] using depth_ult (size m w n) (col_depth m w n i) (binary_depth a _)

def rangeExpr (m w n : Nat) : Expr :=
  .and (.and (ule (size m w n) (size m w n) (col m w n 0) (binary n)) (below m w n 1 w))
    (.and (allTree w (fun i => below m w n (2+i) m))
      (allTree n (fun j => .and (below m w n (left w j) w) (below m w n (right w n j) w))))

def accept (m w n s : Nat) : Expr :=
  .and (rangeExpr m w n) (Counter.fits (size m w n) n s (active m w n))

theorem eval_rangeExpr (b : Data m w n) : (rangeExpr m w n).eval b.env = true ↔ Ranges b := by
  have hw : size m w n ≤ 2 ^ size m w n := Nat.le_of_lt Nat.lt_two_pow_self
  have hn : n < 2 ^ size m w n := fits (by omega)
  have hm := fun i => eval_below b i (a := m) (by omega)
  have hw' := fun i => eval_below b i (a := w) (by omega)
  simp only [rangeExpr, Expr.eval, Bool.and_eq_true, eval_ule _ hw, val_binary _ hn,
    decide_eq_true_eq, eval_allTree, hm, hw']
  change ((b.field 0 ≤ n ∧ _) ∧ _) ↔ _
  constructor
  · rintro ⟨⟨ht, hi⟩, hs, hp⟩
    exact ⟨Nat.lt_succ_of_le ht, hi, fun i => hs _ i.isLt, fun j => hp _ j.isLt⟩
  · rintro ⟨ht, hi, hs, hp⟩
    exact ⟨⟨Nat.le_of_lt_succ ht, hi⟩, fun i h => hs ⟨i, h⟩, fun j h => hp ⟨j, h⟩⟩

theorem eval_accept (b : Data m w n) (s : Nat) :
    (accept m w n s).eval b.env = true ↔ ∃ d, decode s b = some d := by
  have hn : n ≤ 2 ^ size m w n := Nat.le_of_lt (fits (by omega))
  rw [accept, Expr.eval, Bool.and_eq_true, eval_rangeExpr, Counter.eval_fits _ hn,
    ones_active]
  constructor
  · rintro ⟨hr, hc⟩
    exact ⟨build b hr, by rw [decode, dite_eq_left hr, ite_eq_left hc]⟩
  · rintro ⟨d, hd⟩
    obtain ⟨hr, hc⟩ := decode_iff.mp hd
    exact ⟨hr.ranges, by rw [hr.count]; exact hc⟩

theorem depth_rangeExpr (m w n : Nat) : (rangeExpr m w n).depth ≤ 3 * size m w n + 8 := by
  let k := size m w n
  have hn : n ≤ 2 ^ k := Nat.le_of_lt (fits (by omega))
  have hw : w ≤ 2 ^ k := Nat.le_of_lt (fits (by omega))
  have ht := depth_ule (size m w n) (col_depth m w n 0) (binary_depth n _)
  have hi := depth_below m w n 1 w
  have hs := depth_allTree_of_le (f := fun i => below m w n (2+i) m) hw
    (fun i _ => depth_below m w n (2+i) m)
  have hp := depth_allTree_of_le (d := 2*k+6) (f := fun j =>
      Expr.and (below m w n (left w j) w) (below m w n (right w n j) w)) hn
    (fun j _ => Nat.succ_le_succ (Nat.max_le.mpr
      ⟨depth_below m w n _ w, depth_below m w n _ w⟩))
  simp only [rangeExpr, Expr.depth]
  omega

theorem depth_accept (m w n s : Nat) : (accept m w n s).depth ≤ 12 * size m w n + 15 := by
  have := depth_rangeExpr m w n
  have := Counter.depth_fits (size m w n) s (n := n) (f := active m w n)
    (fun i _ => depth_active m w n i)
  simp only [accept, Expr.depth]
  omega

#print axioms eval_accept
#print axioms depth_accept

end CCV.Encoding.Extra.Named
