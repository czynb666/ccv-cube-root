import CCV.Words.Wiring

namespace CCV.Words.Wire

variable {w k d : Nat} {x y : Word}

def push (k : Nat) (x : Word) : Word := fun i => if k ≤ i then x (i-k) else .lit false

private theorem push_zero (ρ : Nat → Bool) (x : Word) {i : Nat} (hi : i ≤ k) :
    val ρ i (push k x) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [val, ih (by omega)]
    simp [push, show ¬ k ≤ i by omega, Expr.eval]

theorem push_full (ρ : Nat → Bool) (x : Word) (k w : Nat) :
    val ρ (k+w) (push k x) = 2^k * val ρ w x := by
  rw [split_val, push_zero ρ x (Nat.le_refl k)]
  simp [push]

theorem push_val (ρ : Nat → Bool) (x : Word) (w k : Nat) :
    val ρ w (push k x) = (2^k * val ρ w x) % 2^w := by
  rw [narrow ρ _ (show w ≤ k+w by omega), push_full]

theorem push_depth (k : Nat) (hx : Shallow w x d) : Shallow w (push k x) d := by
  intro i hi
  unfold push
  split
  · exact hx _ (by omega)
  · exact Nat.zero_le _

/-- Stage `j` selects a shift by `2^j` or the identity using control bit `j`. -/
def barrel (op : Nat → Word → Word) (x y : Word) : Nat → Word
  | 0 => x
  | j+1 =>
    let z := barrel op x y j
    choose (y j) (op (2^j) z) z

theorem barrel_depth {op : Nat → Word → Word}
    (hs : ∀ i {d z}, Shallow w z d → Shallow w (op i z) d)
    (hx : Shallow w x d) (hy : Shallow k y d) :
    Shallow w (barrel op x y k) (d + k*3) := by
  induction k with
  | zero => exact hx
  | succ j ih =>
    have hz := ih (fun i hi => hy i (by omega))
    have hc := hy j (Nat.lt_succ_self _)
    rw [barrel, Nat.succ_mul, ← Nat.add_assoc]
    exact choose_depth (by omega) (hs _ hz) hz

theorem right_val (ρ : Nat → Bool) (x y : Word) (w k : Nat) :
    val ρ w (barrel (drop w) x y k) = val ρ w x / 2^(val ρ k y) := by
  induction k with
  | zero => simp [barrel, val]
  | succ j ih =>
    rw [barrel, choose_val, drop_val, ih, val]
    cases (y j).eval ρ <;> simp [Nat.pow_add, Nat.div_div_eq_div_mul]

theorem left_val (ρ : Nat → Bool) (x y : Word) (w k : Nat) :
    val ρ w (barrel push x y k) = (2^(val ρ k y) * val ρ w x) % 2^w := by
  induction k with
  | zero => simp [barrel, val, Nat.mod_eq_of_lt (val_lt ρ w x)]
  | succ j ih =>
    rw [barrel, choose_val, push_val, ih, val]
    cases (y j).eval ρ with
    | false => simp
    | true =>
      simp only [Bool.toNat_true, Nat.mul_one, ite_true, Nat.mul_mod_mod]
      rw [Nat.add_comm, Nat.pow_add, Nat.mul_assoc]

theorem right_depth (hx : Shallow w x d) (hy : Shallow k y d) :
    Shallow w (barrel (drop w) x y k) (d + k*3) :=
  barrel_depth (fun i => drop_depth i) hx hy

theorem left_depth (hx : Shallow w x d) (hy : Shallow k y d) :
    Shallow w (barrel push x y k) (d + k*3) :=
  barrel_depth (fun i => push_depth i) hx hy

#print axioms right_val
#print axioms left_val
#print axioms barrel_depth

end CCV.Words.Wire
