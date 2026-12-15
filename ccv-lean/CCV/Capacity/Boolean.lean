import CCV.Capacity.Cut
import CCV.Capacity.Pair
import CCV.Lift.ScalarRat

namespace CCV.Capacity

open CCV.Lift.Scalar CCV.Lift.Scalar.Positive

variable {M a b : Nat} {R X Y x y : PosRat} {u v : Bool}

def ticket (hM : 0 < M) (a : Nat) : PosRat := ⟨cap M a, cap_pos hM a⟩

theorem cert_weaken (h : Cert R u X x) (le : x ≤ y) : Cert R u X y := by
  cases u <;> exact le_trans h le

theorem start_cert (hM : 0 < M) (R : PosRat) (u : Bool) : Cert R u (source R u) (ticket hM 0) := by
  apply cert_weaken (source_cert R u)
  exact Rat.le_trans (by decide : (1 : Rat) ≤ 2) (cap_start hM)

theorem half_step (hM : 0 < M) (a : Nat) : ticket hM a + half ≤ ticket hM (a+1) := by
  have ht : (half : PosRat).val ≤ 2 := by decide +kernel
  exact Rat.le_trans (Rat.add_le_add_left.mpr ht) (cap_bump hM a)

theorem half_pad (hM : 0 < M) (a : Nat) : ticket hM a + half ≤ ticket hM (a+2) :=
  le_trans (half_step hM a) (cap_mono (Nat.le_succ (a+1)))

def boolCut (M t : Nat) (u v : Bool) : Nat := if u = v then cut M t 1 else 0

theorem boolCut_fits (M t : Nat) (u v : Bool) : Fits M t 5 (boolCut M t u v) := by
  unfold boolCut
  split
  · exact (cut_fits M t 1).weaken (by decide)
  · exact fits_zero _ _ _

private theorem ordered_cmp (hM : 8 ≤ M) (hab : b ≤ a)
    (hx : Cert R u X (ticket (M := M) (by omega) a))
    (hy : Cert R v Y (ticket (M := M) (by omega) b)) :
    let c := boolCut M (a-b) u v
    ∃ p q, [p,q].Perm [a+c+2,b-c+2] ∧
      Cert R (u && v) (meet R X Y) (ticket (M := M) (by omega) p) ∧
      Cert R (u || v) (join R X Y) (ticket (M := M) (by omega) q) := by
  have hp : 0 < M := by omega
  let c := cut M (a-b) 1
  obtain ⟨hc, hn, _⟩ := cut_spec (t := a-b) hM (show 1 ≤ 5 by decide)
  obtain ⟨hs, hl⟩ := pair_bounds hp hab hc hn
  have sum : ticket hp a + ticket hp b ≤ ticket hp (a+c+2) :=
    Rat.le_trans hs (cap_mono (Nat.le_succ (a+c+1)))
  have par : parallel (ticket hp a) (ticket hp b) + half ≤ ticket hp (b-c+2) :=
    le_trans (add_mono (show parallel (ticket hp a) (ticket hp b) ≤ ticket hp (b-c) from hl)
      (le_refl _)) (half_pad hp (b-c))
  cases u <;> cases v
  · obtain ⟨left, right⟩ := cmp_ff hx hy
    exact ⟨_, _, .swap _ _ [], cert_weaken left par, cert_weaken right sum⟩
  · obtain ⟨left, right⟩ := cmp_ft hx hy
    exact ⟨_, _, .refl _, cert_weaken left (half_pad hp a), cert_weaken right (half_pad hp b)⟩
  · obtain ⟨left, right⟩ := cmp_tf hx hy
    exact ⟨_, _, .swap _ _ [], cert_weaken left (half_pad hp b), cert_weaken right (half_pad hp a)⟩
  · obtain ⟨left, right⟩ := cmp_tt hx hy
    exact ⟨_, _, .refl _, cert_weaken left sum, cert_weaken right par⟩

/-- Exponents remain in port order. Only the budget calculation sorts the inputs. -/
theorem boolean_cmp (hM : 8 ≤ M)
    (hx : Cert R u X (ticket (M := M) (by omega) a))
    (hy : Cert R v Y (ticket (M := M) (by omega) b)) :
    let hi := max a b
    let lo := min a b
    let c := boolCut M (hi-lo) u v
    ∃ p q, [p,q].Perm [hi+c+2,lo-c+2] ∧
      Cert R (u && v) (meet R X Y) (ticket (M := M) (by omega) p) ∧
      Cert R (u || v) (join R X Y) (ticket (M := M) (by omega) q) := by
  dsimp only
  rcases Nat.le_total b a with h | h
  · rw [Nat.max_eq_left h, Nat.min_eq_right h]
    exact ordered_cmp hM h hx hy
  · rw [Nat.max_eq_right h, Nat.min_eq_left h]
    have sc : boolCut M (b-a) u v = boolCut M (b-a) v u := by cases u <;> cases v <;> rfl
    have sm : meet R X Y = meet R Y X := by rw [meet, meet, parallel, parallel, add_comm]
    have sj : join R X Y = join R Y X := by rw [join, join, add_comm]
    rw [sc, sm, sj, Bool.and_comm u v, Bool.or_comm u v]
    exact ordered_cmp hM h hy hx

#print axioms start_cert
#print axioms boolean_cmp

end CCV.Capacity
