import CCV.MixedSchedule.BootRound

namespace CCV.MixedSchedule.Boot

open Spin Lift.Mixed

variable {n b c t : Nat} {x y : Rat} {A B : Mat n}

/-- A bound on the reduced integers, before multiplication by the grid factor. -/
def Short (b : Nat) (x : Rat) := x.num.natAbs ≤ 2^b ∧ x.den ≤ 2^b

theorem Short.mono (hx : Short b x) (h : b ≤ c) : Short c x :=
  let hp := Nat.pow_le_pow_right (by decide : 0 < 2) h
  ⟨Nat.le_trans hx.1 hp, Nat.le_trans hx.2 hp⟩

theorem Short.zero (b : Nat) : Short b 0 := ⟨Nat.zero_le _, Nat.two_pow_pos b⟩
theorem Short.one (b : Nat) : Short b 1 := ⟨Nat.two_pow_pos b, Nat.two_pow_pos b⟩

private theorem reduced (z : Int) (d : Nat) :
    (z / (z.natAbs.gcd d : Int)).natAbs ≤ z.natAbs := by
  have hd : (z.natAbs.gcd d : Int) ∣ z := by
    obtain ⟨r, hr⟩ := Nat.gcd_dvd_left z.natAbs d
    have e := congrArg (fun s : Nat => (s : Int)) hr
    simp only [Int.natCast_mul] at e
    by_cases h : 0 ≤ z
    · exact ⟨r, by omega⟩
    · exact ⟨-(r : Int), by rw [Int.mul_neg]; omega⟩
  rw [Int.natAbs_ediv_of_dvd hd]
  exact Nat.div_le_self ..

theorem Short.add (hx : Short b x) (hy : Short c y) : Short (b+c+1) (x+y) := by
  have h₁ : (x.num * (y.den : Int)).natAbs ≤ 2^b * 2^c := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul hx.1 hy.2
  have h₂ : (y.num * (x.den : Int)).natAbs ≤ 2^b * 2^c := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]; exact Nat.mul_le_mul hx.2 hy.1
  rw [Short, Rat.num_add, Rat.den_add, Nat.pow_succ, Nat.pow_add]
  exact ⟨Nat.le_trans (reduced _ _) (by omega), Nat.le_trans (Nat.div_le_self ..)
    (Nat.le_trans (Nat.mul_le_mul hx.2 hy.2) (by omega))⟩

theorem Short.neg (hx : Short b x) : Short b (-x) := by simpa [Short] using hx

theorem Short.sub (hx : Short b x) (hy : Short c y) : Short (b+c+1) (x-y) := by
  rw [show x-y = x + -y by grind]; exact hx.add hy.neg

theorem Short.mul (hx : Short b x) (hy : Short c y) : Short (b+c) (x*y) := by
  rw [Short, Rat.num_mul, Rat.den_mul, Nat.pow_add]
  refine ⟨Nat.le_trans (reduced _ _) ?_, Nat.le_trans (Nat.div_le_self ..) (Nat.mul_le_mul hx.2 hy.2)⟩
  rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx.1 hy.1

theorem Short.inv (hx : Short b x) : Short b x⁻¹ := by
  rw [Short, Rat.num_inv, Rat.den_inv, Int.natAbs_mul, Int.natAbs_natCast]
  have hs : x.num.sign.natAbs ≤ 1 := by
    rcases x.num with (_ | k) | k
    · exact Nat.zero_le _
    · exact Nat.le_refl 1
    · exact Nat.le_refl 1
  refine ⟨Nat.le_trans (Nat.mul_le_mul_right _ hs) (by rw [Nat.one_mul]; exact hx.2), ?_⟩
  split
  · exact Nat.two_pow_pos _
  · exact hx.1

theorem Short.div (hx : Short b x) (hy : Short c y) : Short (b+c) (x/y) := by
  rw [Rat.div_def]; exact hx.mul hy.inv

structure Bounded (b : Nat) (A : Mat n) : Prop where
  a : Short b A.a
  z : ∀ i, Short b (A.z i)

theorem Bounded.mono (h : Bounded b A) (e : b ≤ c) : Bounded c A :=
  ⟨h.a.mono e, fun i => (h.z i).mono e⟩

theorem Bounded.scalar (h : Short b x) : Bounded b (Spin.scalar (n := n) x) :=
  ⟨h, fun _ => Short.zero b⟩

theorem Bounded.add (ha : Bounded b A) (hb : Bounded c B) : Bounded (b+c+1) (Spin.add A B) :=
  ⟨ha.a.add hb.a, fun i => (ha.z i).add (hb.z i)⟩

theorem Bounded.inv (ha : Bounded b A) (hd : Short c (det A)) : Bounded (c+b) (Spin.inv A) :=
  ⟨hd.inv.mul ha.a, fun i => hd.inv.mul (ha.z i).neg⟩

private theorem short_nat (h : n ≤ 2^t) : Short t (n : Rat) := by
  simpa [Short] using And.intro h (show 1 ≤ 2^t from Nat.two_pow_pos t)

private theorem short_sigma (h : n ≤ 2^t) : Short (2*t+2) (Four.sigma n) := by
  have hn := short_nat h
  have ht : Short 1 2 := by unfold Short; decide +kernel
  exact (hn.div (ht.mul (hn.sub (Short.one 0)))).mono (by omega)

private theorem bound_P (h : n ≤ 2^t) (i : Fin n) : Bounded (t+2) (P i) := by
  have half : Short 1 (1/2) := by unfold Short; decide +kernel
  refine ⟨half.mono (by omega), fun j => ?_⟩
  have hs : Short 0 (Four.spike i 1 j) := by
    unfold Four.spike; split
    · exact Short.one _
    · exact Short.zero _
  exact (half.mul (hs.sub ((Short.one 0).div (short_nat h)))).mono (by omega)

theorem bound_raw (h : n ≤ 2^t) (f : Form n) : Bounded (2*t+5) (Spin.Mixed.rawUnit f) := by
  have ht := (Short.one 0).add (Short.one 0)
  cases f with
  | neg | splitP => exact .scalar (Short.one _)
  | meet => exact .scalar (ht.inv.mono (by omega))
  | join => exact .scalar (ht.mono (by omega))
  | dual => exact .scalar ((short_sigma h).mono (by omega))
  | splitQ => exact .scalar ((short_sigma h).inv.mono (by omega))
  | pack i j => exact ((bound_P h i).add (bound_P h j)).mono (by omega)

theorem bound_shift (h : n ≤ 2^t) (f : Form n) :
    Bounded (2*t+6) (add (Spin.Mixed.rawUnit f) (scalar 1)) :=
  (bound_raw h f).add (.scalar (Short.one 0))

/-- This estimate also covers unselected headers with equal pack labels. -/
private theorem pack_det (hn : 2 ≤ n) (h : n ≤ 2^t) (i j : Fin n) :
    Short (2*t+2) (det (add (P i) (P j))) := by
  by_cases he : i = j
  · subst j
    have h2 : add (P i) (P i) = scl 2 (P i) := by
      apply Mat.ext
      · simp only [add, scl]; grind
      · intro k; simp only [add, scl, Four.plus, Four.scale]; grind
    rw [h2, det_scl, det_P hn, Rat.mul_zero]
    exact Short.zero _
  have e : det (add (P i) (P j)) = Four.sigma n := by
    simpa only [scl_one, Rat.mul_one] using det_pack_P hn he 1 1
  rw [e]; exact short_sigma h

theorem bound_shift_inv (hn : 2 ≤ n) (h : n ≤ 2^t) (f : Form n) :
    Bounded (4*t+11) (inv (add (Spin.Mixed.rawUnit f) (scalar 1))) := by
  have hb := bound_shift h f
  rcases Spin.Mixed.raw_cases hn f with ⟨s, _, he⟩ | ⟨i, j, rfl⟩
  · rw [he, add_scalar] at hb ⊢
    rw [inv_scalar]
    exact .scalar (hb.a.inv.mono (by omega))
  · let A := add (P i) (P j)
    have ha : A.a = 1 := by change (1/2 : Rat) + 1/2 = 1; grind
    have hd : det (add A (scalar 1)) = det A + 3 := by
      simp only [det, add, scalar, ha, dot_plus_left, dot_plus_right, dot_zero_left, dot_zero_right]
      grind
    have hs : Short (2*t+5) (det (add A (scalar 1))) := by
      rw [hd]; exact (pack_det hn h i j).add (show Short 2 3 by unfold Short; decide +kernel)
    exact (hb.inv hs).mono (by omega)

#print axioms bound_raw
#print axioms bound_shift
#print axioms bound_shift_inv

end CCV.MixedSchedule.Boot
