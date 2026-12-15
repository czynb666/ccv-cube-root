import CCV.MixedDigits.Base
import CCV.MixedCoefficients.ArithmeticTree

namespace CCV.MixedDigits.UnaryRow
open MixedCoefficients MixedSeries MixedStatic

variable {n k : Nat}

private theorem sum_spike (i : Fin n) (x : Fraction) : fsum (fspike i x) = x := by
  have step (l : List (Fin n)) (hl : l.Nodup) :
      fsumOn (fspike i x) l = if i ∈ l then x else fzero := by
    induction l with
    | nil => simp [fsumOn]
    | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
      rw [fsumOn, ih hl]
      by_cases h : a = i
      · subst a; simp [fspike, ha, fadd_zero]
      · simp [fspike, h, Ne.symm h, fzero_add]
  rw [fsum, step _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange i)]

private theorem sum_add (x y : Fin n → Fraction) :
    fsum (fun i => fadd (x i) (y i)) = fadd (fsum x) (fsum y) := by
  unfold fsum
  induction List.finRange n with
  | nil => rfl
  | cons i is ih =>
    simp only [fsumOn, ih]
    rw [fadd_assoc, ← fadd_assoc (y i), fadd_comm (y i) (fsumOn x is),
      fadd_assoc (fsumOn x is), fadd_assoc]

theorem probe_ne_last {r : Nat} (hz : r % (k+1) ≠ 0) : (Field.A r).probe k ≠ Fin.last k := by
  rw [Ne, Fin.ext_iff]
  change r % (k+1) - 1 ≠ k
  have hm : r % (k+1) < k+1 := Nat.mod_lt r (Nat.succ_pos k)
  omega

/-- The fibre sum has only two possible contributions. The images can coincide. -/
theorem perm_sum (r : Nat) (f : Fin (k+1) → Fin (k+1)) (i : Fin (k+1)) :
    (mrelabel f (mbasis k (r % (k+1)))).z i =
      if r % (k+1) = 0 then fzero
      else fadd (fspike (f ((Field.A r).probe k)) fone i)
        (fspike (f (Fin.last k)) (fneg fone) i) := by
  simp only [mrelabel]
  by_cases hz : r % (k+1) = 0
  · rw [ite_eq_left hz, ← sum_spike (Fin.last k) fzero]
    apply congrArg fsum
    funext u
    rw [mbasis_z, ite_eq_left hz]
    simp [fspike]
  have hne := probe_ne_last hz
  rw [ite_eq_right hz, ← sum_spike ((Field.A r).probe k) (fspike _ fone i),
    ← sum_spike (Fin.last k) (fspike _ (fneg fone) i), ← sum_add]
  apply congrArg fsum
  funext u
  rw [mbasis_z, ite_eq_right hz]
  by_cases hl : u = Fin.last k
  · subst u; simp [fspike, Ne.symm hne, fzero_add]
  by_cases hp : u = (Field.A r).probe k
  · subst u; simp [fspike, hne, fadd_zero]
  simp [fspike, hp, hl, fzero_add]

/-- Tags 0, 1 and 2 denote zero, one and minus one, respectively. -/
def tagTerm (b : Nat) : Term n := if b = 1 then .one else if b = 2 then .neg .one else .zero

def permTag (k r c x y : Nat) : Nat :=
  if r % (k+1) = 0 then (if c = 0 then 1 else 0)
  else if c < k+1 then
    if c = x+1 then (if c = y+1 then 0 else 1) else if c = y+1 then 2 else 0
  else 0

theorem valid_tagTerm (b j : Nat) : Term.Valid j 1 (tagTerm (n := n) b) := by
  unfold tagTerm
  split
  · exact .one
  split
  · exact .neg .one
  · exact .zero

theorem eval_permTag (f : Fin (k+1) → Fin (k+1)) (j c r : Nat) :
    (tagTerm (n := k+1) (permTag k r c (f ((Field.A r).probe k)).val (f (Fin.last k)).val)).eval j =
      mcoord (mrelabel f (mbasis k (r % (k+1)))) c := by
  cases c with
  | zero =>
    simp only [permTag, Nat.zero_ne_add_one, ite_false, ite_true, Nat.succ_pos,
      mcoord, mrelabel, mbasis, load]
    split <;> rfl
  | succ c =>
    rw [mcoord]
    split
    next hc =>
      rw [perm_sum]
      simp only [permTag, Nat.succ_lt_succ_iff, hc, Nat.add_right_cancel_iff,
        Nat.succ_ne_zero, ite_true, ite_false, fspike, Fin.ext_iff, Fin.val_castSucc]
      split
      · rfl
      split <;> split <;> rfl
    next hc =>
      simp only [permTag, Nat.succ_lt_succ_iff, hc, Nat.succ_ne_zero, ite_false, ite_self]
      rfl

#print axioms perm_sum
#print axioms eval_permTag

end CCV.MixedDigits.UnaryRow
