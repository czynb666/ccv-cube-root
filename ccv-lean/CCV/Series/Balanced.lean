import CCV.Series.Width

namespace CCV.Series

def block (n : Nat) (z : IVec) : Nat → Nat → Int
  | 0, a => if a < n then z a else 0
  | d+1, a => block n z d a + block n z d (a + 2^d)

def balanced (n : Nat) (z : IVec) := block n z (rounds n) 0

variable {w n a d : Nat} {z : IVec}

private theorem isum_add (n : Nat) (f u : IVec) :
    isum n (fun i => f i + u i) = isum n f + isum n u := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [isum, ih]; omega

theorem block_eq (n : Nat) (z : IVec) (d a : Nat) :
    block n z d a = isum n (fun i => if a ≤ i ∧ i < a+2^d then z i else 0) := by
  induction d generalizing a with
  | zero =>
    rw [block, Nat.pow_zero]
    induction n with
    | zero => rw [ite_eq_right (Nat.not_lt_zero _), isum]
    | succ n ih =>
      rw [isum, ← ih]
      by_cases h : a = n
      · subst a; simp
      · rw [ite_eq_right (show ¬ (a ≤ n ∧ n < a+1) by omega), Int.add_zero]
        split <;> split <;> first | rfl | omega
  | succ d ih =>
    rw [block, ih, ih, ← isum_add, Nat.pow_succ, Nat.mul_two]
    apply congrArg (isum n)
    funext j
    split <;> split <;> split <;> omega

theorem balanced_eq (n : Nat) (z : IVec) : balanced n z = isum n z := by
  rw [balanced, block_eq]
  have h (l : Nat) (hl : l ≤ n) :
      isum l (fun i => if 0 ≤ i ∧ i < 0+2^rounds n then z i else 0) = isum l z := by
    induction l with
    | zero => rfl
    | succ l ih =>
      have := rounds_cover n
      rw [isum, ih (by omega), ite_eq_left (by omega), isum]
  exact h _ (Nat.le_refl _)

theorem SumFits.block (h : SumFits w n z) (d a : Nat) : Signed w (block n z d a) := by
  rw [block_eq]
  simpa only [decide_eq_true_eq] using h (fun i => decide (a ≤ i ∧ i < a+2^d))

theorem SumFits.balanced (h : SumFits w n z) : Signed w (balanced n z) :=
  h.block _ _

def bmm (m : Nat) (P S : IMat) : IMat :=
  fun i j => balanced m (fun k => P i k * S k j)

theorem bmm_eq (m : Nat) (P S : IMat) : bmm m P S = imm m P S := by
  funext i j
  exact balanced_eq _ _

theorem idbl_balanced (B m : Nat) (A : IMat) (d : Nat) :
    let (P,S) := idbl B m A d
    idbl B m A (d+1) = (bmm m P P, fun i j => S i j * radix (2^d*B) + bmm m P S i j) := by
  simp only [idbl, bmm_eq]

theorem irhs_balanced (B m : Nat) (g : Nat → Row) (C : IMat) (n i : Nat) :
    let unit := radix ((n+1)*B*m)
    irhs B m g C n i = match g i with
      | .plus => if n = 0 then unit else 0
      | .minus => (-1:Int)^(n+1) * unit
      | .inv a => -balanced n (iconv C a i n)
      | .avg _ _ => 0 := by
  simp only [irhs, balanced_eq]
  cases g i <;> rfl

theorem itable_balanced (B m : Nat) (g : Nat → Row) (w : IVec) (n : Nat) :
    let old := itable B m g w n
    let next := fun i => balanced m (idot B m g (igeom B m g w) old n i) / radix (2^rounds m*B)
    itable B m g w (n+1) = fun i k => if k = n+1 then next i else old i k := by
  simp only [itable, ifill, balanced_eq]

theorem ievaluate_balanced (B m : Nat) (g : Nat → Row) (w : IVec) (i : Nat) :
    ievaluate B m g w i = balanced (B+1) (isubst B m (itable B m g w B i)) :=
  (balanced_eq _ _).symm

#print axioms balanced_eq
#print axioms SumFits.block
#print axioms idbl_balanced
#print axioms irhs_balanced
#print axioms itable_balanced
#print axioms ievaluate_balanced

end CCV.Series
