import CCV.BooleanGraph
import CCV.Encoding.Compile
import CCV.Encoding.ExtraRouting

namespace CCV.NamedGraph

open Encoding Encoding.Extra Encoding.Extra.Named Words Model

variable {m w n s i t : Nat} {b : Data m w n} {d : Task m w n}

def bits (m w n : Nat) := size m w n + 1
def rows (w n : Nat) := w + n
def length (m w n : Nat) := rows w n * stride (bits m w n)
def tape (m w n : Nat) := m + size m w n * (2+w+n+n)
def height (m w n : Nat) := 17 * size m w n + 18

private theorem digit_val (x : Word) (a k : Nat) (ρ : Nat → Bool) :
    (Wire.low a x k).eval ρ = (val ρ a x).testBit k := by
  by_cases h : k < a
  · let f : Nat → Bool := fun j => (x j).eval ρ
    have e : val ρ a x = val f a (fun j => .var (0+j)) :=
      val_congr fun j _ => by simp [Expr.eval, f]
    rw [e, testBit_val_var f 0 h, Wire.low, ite_eq_left h, Nat.zero_add]
  · have he := Nat.lt_of_lt_of_le (val_lt ρ a x)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt h))
    rw [Nat.testBit_lt_two_pow he, Wire.low, ite_eq_right h]
    rfl

def sourceBit (m w n i k : Nat) : Expr :=
  if k < 3 then .lit ((1 : Nat).testBit k) else
    if k < 3 + bits m w n then Wire.low (size m w n) (col m w n (2+i)) (k-3)
    else .lit false

def pairBit (m w n j k : Nat) : Expr :=
  if k < 3 then .lit ((6 : Nat).testBit k) else
    if k < 3 + bits m w n then Wire.low (bits m w n) (first m w n j) (k-3)
    else Wire.low (bits m w n) (second m w n j) (k-(3+bits m w n))

def emitBit (m w n i k j : Nat) : Expr :=
  .and (active m w n j) (.and (eqWordConst (size m w n) i (rank m w n j)) (pairBit m w n j k))

/-- Each record position searches the original pairs in parallel by active rank. -/
def rowBit (m w n i k : Nat) : Expr :=
  .or (if i < w then sourceBit m w n i k else .lit false) (anyTree n (emitBit m w n i k))

def description (m w n j : Nat) : Expr :=
  rowBit m w n (j / stride (bits m w n)) (j % stride (bits m w n))

private theorem source_eval (b : Data m w n) (i k : Nat) :
    (sourceBit m w n i k).eval b.env =
      (encodeRow (.input (b.field (2+i)))).bit (bits m w n) k := by
  simp only [sourceBit, Row.bit, encodeRow]
  split
  · rfl
  · split
    · exact digit_val _ _ _ _
    · simp [Expr.eval]

private theorem pair_eval (b : Data m w n) (j k : Nat) :
    (pairBit m w n j k).eval b.env =
      (encodeRow (.cmp (val b.env (bits m w n) (first m w n j))
        (val b.env (bits m w n) (second m w n j)))).bit (bits m w n) k := by
  simp only [pairBit, Row.bit, encodeRow]
  split
  · rfl
  · split <;> exact digit_val _ _ _ _

private def atRow (m w n i k : Nat) (gs : List BGate) :=
  (encodeRow (gs[i]?.getD .pad)).bit (bits m w n) k

private theorem emit_eval (h : Reads b d) (i k : Nat) (ht : t < n) :
    (emitBit m w n i k t).eval b.env =
      ((active m w n t).eval b.env &&
        (decide ((assemble m w n b.env t).length = i) && (pairBit m w n t k).eval b.env)) := by
  have hl : (assemble m w n b.env t).length = val b.env (size m w n) (rank m w n t) := by
    rw [assemble_take h (Nat.le_of_lt ht), Model.Named.compile_length, val_rank h (Nat.le_of_lt ht)]
  rw [emitBit, Expr.eval, Expr.eval, hl]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, eval_eqWordConst, decide_eq_true_eq]

private theorem at_snoc (a k : Nat) (b : Data m w n) (gs : List BGate) (t : Nat) :
    atRow m w n a k (gs ++ row m w n b.env t) =
      (atRow m w n a k gs || ((active m w n t).eval b.env &&
        (decide (gs.length = a) && (pairBit m w n t k).eval b.env))) := by
  rw [row]
  split
  next ha =>
    rw [ha, Bool.true_and, pair_eval]
    by_cases lt : a < gs.length
    · simp [atRow, List.getElem?_append_left lt, Nat.ne_of_gt lt]
    · by_cases eq : gs.length = a
      · subst a
        simp [atRow, encodeRow, Row.bit, bits]
        rfl
      · have hs : (gs ++ [BGate.cmp (val b.env (size m w n+1) (first m w n t))
            (val b.env (size m w n+1) (second m w n t))]).length ≤ a := by simp; omega
        rw [atRow, List.getElem?_eq_none hs, atRow, List.getElem?_eq_none (by omega)]
        simp [eq]
  next ha => simp [Bool.eq_false_iff.mpr ha]

private theorem at_eval (h : Reads b d) (i k : Nat) (ht : t ≤ n) :
    atRow m w n i k (assemble m w n b.env t) = true ↔
      (if i < w then sourceBit m w n i k else Expr.lit false).eval b.env = true ∨
      ∃ j, j < t ∧ (emitBit m w n i k j).eval b.env = true := by
  induction t with
  | zero =>
    rw [assemble]
    by_cases hi : i < w
    · simp [atRow, hi, source_eval, col, Tape.field]
    · rw [atRow, List.getElem?_eq_none (by simp; omega)]
      simp [hi, encodeRow, Row.bit, Expr.eval]
  | succ t ih =>
    rw [assemble, at_snoc, ← emit_eval h i k ht, Bool.or_eq_true, ih (by omega)]
    constructor
    · rintro ((a | ⟨j,hj,e⟩) | e)
      · exact .inl a
      · exact .inr ⟨j,by omega,e⟩
      · exact .inr ⟨t,Nat.lt_succ_self _,e⟩
    · rintro (a | ⟨j,hj,e⟩)
      · exact .inl (.inl a)
      · by_cases hjt : j = t
        · exact .inr (hjt ▸ e)
        · exact .inl (.inr ⟨j,by omega,e⟩)

theorem description_eval (h : Reads b d) (j : Nat) :
    (description m w n j).eval b.env = encodeNet (bits m w n) d.gates j := by
  rw [← assemble_eq h]
  apply Bool.eq_iff_iff.mpr
  rw [description, rowBit, Expr.eval, Bool.or_eq_true, eval_anyTree]
  exact (at_eval h _ _ (Nat.le_refl n)).symm

theorem description_depth (m w n j : Nat) : (description m w n j).depth ≤ height m w n := by
  let K := size m w n
  have hn : n ≤ 2^K := Nat.le_of_lt (fits (by omega))
  have hk : K ≤ 2^K := Nat.le_of_lt Nat.lt_two_pow_self
  have hp (a k : Nat) : (pairBit m w n a k).depth ≤ 15*K+14 := by
    have h := (route_depth m w n 0).2.2.2 a
    unfold pairBit
    split
    · exact Nat.zero_le _
    · split
      · exact Wire.low_depth (k-3+1) h.2.1 _ (Nat.lt_succ_self _)
      · exact Wire.low_depth (k-(3+bits m w n)+1) h.2.2 _ (Nat.lt_succ_self _)
  have hs (i k : Nat) : (sourceBit m w n i k).depth ≤ 0 := by
    unfold sourceBit
    split
    · exact Nat.le_refl 0
    · split
      · exact Wire.low_depth (k-3+1) (col_depth m w n (2+i)) _ (Nat.lt_succ_self _)
      · exact Nat.le_refl 0
  have he (i k a : Nat) : (emitBit m w n i k a).depth ≤ 16*K+17 := by
    have hh := depth_eqWordConst_of_le i hk (depth_rank m w n a)
    have ha := depth_active m w n a
    have hb := hp a k
    simp only [emitBit, Expr.depth]
    unfold K at *
    omega
  have hh (i k : Nat) := depth_anyTree_of_le (f := emitBit m w n i k) hn (fun a _ => he i k a)
  unfold description rowBit height
  rw [Expr.depth]
  apply Nat.succ_le_succ
  exact Nat.max_le.mpr ⟨by split; exact Nat.le_trans (hs _ _) (Nat.zero_le _); exact Nat.zero_le _,
    Nat.le_trans (hh _ _) (by unfold K; omega)⟩

#print axioms description_eval
#print axioms description_depth

end CCV.NamedGraph
