import CCV.Series.IntegerEval
import CCV.Series.Norm

namespace CCV.Series

/-- Signed width includes one sign bit and room for equality in a power-of-two bound. -/
def frac (B m : Nat) := (B+3)*B*m
def expo (B m : Nat) := rounds m + (2*B+4)
def width (B m : Nat) := frac B m + expo B m + 2

def Signed (w : Nat) (z : Int) : Prop := -radix (w-1) ≤ z ∧ z < radix (w-1)

/-- The sum over any selected subset fits, including every node in a balanced sum tree. -/
def SumFits (w n : Nat) (z : IVec) : Prop :=
  ∀ b : Nat → Bool, Signed w (isum n (fun i => if b i then z i else 0))

variable {w n k p e B m : Nat} {z : IVec} {x : Rat} {f : Seq}

theorem SumFits.term (h : SumFits w n z) (hk : k < n) : Signed w (z k) := by
  have eq (l : Nat) : isum l (fun i => if decide (i = k) then z i else 0) =
      if k < l then z k else 0 := by
    induction l with
    | zero => simp [isum]
    | succ l ih =>
      rw [isum, ih]
      simp only [decide_eq_true_eq]
      split <;> split <;> split <;> first | omega | subst l; omega
  have he := h (fun i => decide (i = k))
  rwa [eq, ite_eq_left hk] at he

theorem SumFits.prefix (h : SumFits w n z) (hk : k ≤ n) : Signed w (isum k z) := by
  have eq : isum n (fun i => if decide (i < k) then z i else 0) = isum k z := by
    clear h
    induction hk with
    | refl =>
      have allOn (l : Nat) (hl : l ≤ k) :
          isum l (fun i => if decide (i < k) then z i else 0) = isum l z := by
        induction l with
        | zero => rfl
        | succ l ih =>
          rw [isum, ih (by omega), ite_eq_left (decide_eq_true (show l < k from hl)), isum]
      exact allOn _ (Nat.le_refl _)
    | @step n hn ih =>
      have he : ¬ n < k := Nat.not_lt_of_le hn
      rw [isum, ih, ite_eq_right (by simp [he]), Int.add_zero]
  have he := h (fun i => decide (i < k))
  rwa [eq] at he

theorem SumFits.total (h : SumFits w n z) : Signed w (isum n z) := h.prefix (Nat.le_refl _)

theorem frac_le (hk : k ≤ B) (m : Nat) : (k+3)*B*m ≤ frac B m :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk 3))

theorem col_le (hk : k ≤ B) (m : Nat) : k*B*m ≤ frac B m :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

theorem output_le (B : Nat) (hm : 0 < m) : outputScale B m ≤ frac B m := by
  unfold outputScale frac
  rw [Nat.add_mul B 3, Nat.add_mul _ (3*B), Nat.mul_comm B 3, Nat.add_comm (3*B)]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hm) _

theorem block_le {d : Nat} (hd : d ≤ rounds m) (hm : 0 < m) (B : Nat) :
    2^d*B ≤ frac B m :=
  Nat.le_trans (block_budget hd hm B) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

theorem temp_le (hk : k ≤ B) (hm : 0 < m) : temp B m k ≤ frac B m :=
  Nat.le_trans (temp_budget hm B k) (frac_le hk m)

theorem Grid.signed (h : Grid p x) (hp : p ≤ frac B m) (he : e ≤ expo B m)
    (hx : -(2:Rat)^e ≤ x ∧ x ≤ 2^e) : Signed (width B m) (encode p x) := by
  have hh := (h.fits hx).2
  have hm : radix (p+e+1) ≤ radix (width B m-1) := Int.ofNat_le.mpr
    (Nat.pow_le_pow_right (by decide) (by unfold width; omega))
  unfold Signed
  omega

private theorem select_le (n : Nat) (f : Seq) (b : Nat → Bool) :
    rowL1 n (fun i => if b i then f i else 0) ≤ rowL1 n f := by
  unfold rowL1
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    rw [rs_succ, rs_succ]
    have t : rowAbs (if b n then f n else 0) ≤ rowAbs (f n) := by
      split
      · exact Rat.le_refl
      · unfold rowAbs; grind
    exact Rat.le_trans (Rat.add_le_add_right.mpr ih) (Rat.add_le_add_left.mpr t)

theorem sum_fits_of_bound (hp : p ≤ frac B m) (he : e ≤ expo B m)
    (hf : ∀ j, j < n → Grid p (f j)) (hz : ∀ j, j < n → z j = encode p (f j))
    (hb : rowL1 n f ≤ (2:Rat)^e) : SumFits (width B m) n z := by
  intro b
  let v : Seq := fun j => if b j then f j else 0
  have hv (j : Nat) (hj : j < n) : Grid p (v j) := by
    unfold v
    split
    · exact hf j hj
    · exact grid_zero _
  have hvz : ∀ j, j < n → (if b j then z j else 0) = encode p (v j) := by
    intro j hj
    unfold v
    split
    · exact hz j hj
    · exact (encode_zero _).symm
  rw [encode_rs hv hvz]
  exact (grid_rs hv).signed hp he (rowL1_prefix (Rat.le_trans (select_le n f b) hb) (Nat.le_refl _))

#print axioms sum_fits_of_bound
#print axioms SumFits.term
#print axioms SumFits.prefix

end CCV.Series
