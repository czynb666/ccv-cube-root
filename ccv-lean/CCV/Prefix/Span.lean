import CCV.Prefix.Local

namespace CCV.Prefix

theorem gap_sum (xs : List Nat) (k : Nat) :
    psum (gap xs) k + rank xs (k+1) = top xs 1 := by
  induction k with
  | zero => simp [psum, rank]
  | succ k ih =>
    rw [psum, Nat.add_assoc, gap, Nat.sub_add_cancel (rank_anti xs (Nat.succ_pos k))]
    exact ih

/-- Clipping may leave a positive historical increment arbitrarily far out in
the padded tail. It is the gap, not necessarily the increment, that vanishes. -/
theorem energy_stable (H : Nat → Nat) (xs : List Nat) {p k : Nat}
    (hp : 0 < p) (hk : xs.length ≤ k) : energy H xs p k = energy H xs p xs.length := by
  unfold energy
  induction hk with
  | refl => rfl
  | @step j h ih =>
    rw [psum, ih, gap, rank_eq_zero_of_length_lt xs (Nat.lt_succ_of_le h), Nat.zero_sub,
      Nat.zero_pow hp, Nat.mul_zero, Nat.add_zero]

theorem transfer_span {H : Nat → Nat} {a b t : Nat} {U : List Nat}
    (old : ∀ j, top (a :: b :: U) j ≤ H j) (width : a ≤ b+t) (c k : Nat) :
    let ys := (a+c) :: (b-c) :: U
    psum (fun i => if 0 < rise H ys i then gap ys i else 0) k ≤ t + 2*c := by
  intro ys
  let h (i : Nat) := if 0 < rise H ys i then 1 else 0
  have win (i : Nat) (hi : 1 ≤ i) (pos : 0 < h i) :
      h i ≤ 1 ∧ rank ys i ≤ a+c ∧ b-c ≤ rank ys (i+1) := by
    by_cases hit : 0 < rise H ys i
    · exact ⟨by simp [h, hit], (transfer_contact old hi hit).2.2⟩
    · simp [h, hit] at pos
  have span := (window_energy (z := rank ys) (fun _ hi => rank_anti ys hi) win k).1
  have eq : (fun i => h i * (rank ys i - rank ys (i+1))^1) =
      (fun i => if 0 < rise H ys i then gap ys i else 0) := by
    funext i
    by_cases hit : 0 < rise H ys i <;> simp [h, hit, gap]
  rw [eq, Nat.pow_one, Nat.one_mul] at span
  exact Nat.le_trans span (by omega)

#print axioms gap_sum
#print axioms energy_stable
#print axioms transfer_span

end CCV.Prefix
