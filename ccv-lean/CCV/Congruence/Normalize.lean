import CCV.Congruence.Bridge
import CCV.Congruence.LocalBounds
import CCV.Congruence.Perm
import CCV.Congruence.Maps

namespace CCV.Congruence

open CCV.Ball CCV.Spin CCV.Lift.Mixed

variable {n : Nat} {V : Type} [Space V] (R : Rep n V)

def AtIdentity (R : Rep n V) (A : Mat n) := Lower (1/4) (R.op A) ∧ Upper 2 (R.op A)

private theorem at_one : AtIdentity R (scalar 1) := by
  constructor <;> intro u <;> rw [R.q_scalar] <;> have := N_nonneg u <;> grind

theorem un_identity (hn : 3 ≤ n) (a : Linear n) (ha : UnOK (.lin a)) :
    AtIdentity R ((unitAlg R).un (.lin a) (scalar 1)) := by
  have hn2 : 2 ≤ n := by omega
  cases a with
  | dual =>
    change AtIdentity R (scl ((ops R).sigma).a (hat (scalar 1)))
    rw [Spin.Mixed.sigma_eq R hn2, hat_scalar, scl_scalar, Rat.mul_one]
    exact raw_bounds R hn .dual (by simp)
  | perm f =>
    change AtIdentity R (relabel f (scalar 1))
    rw [Spin.Mixed.perm_scalar (f := f) ha]; exact at_one R
  | ellP i =>
    change AtIdentity R (scalar (ellP i (scalar 1)))
    rw [ellP_scalar]; exact at_one R
  | scaledQ i =>
    change AtIdentity R (scl (inv ((ops R).sigma)).a (scalar (ellQ i (scalar 1))))
    rw [Spin.Mixed.sigma_eq R hn2, inv_scalar, ellQ_scalar, scl_scalar, Rat.mul_one]
    exact raw_bounds R hn (.splitQ i) (by simp)

theorem bin_identity (hn : 3 ≤ n) (b : Binary n) (hb : BinOK b) :
    AtIdentity R ((unitAlg R).bin b (scalar 1) (scalar 1)) := by
  cases b with
  | seed t =>
    let S := (ops R).proj t
    change AtIdentity R (add (scl 1 S) (scl 1 (sub (scalar 1) S)))
    rw [scl_one, scl_one, Spin.Mixed.add_compl]; exact at_one R
  | add =>
    change AtIdentity R (add (scalar 1) (scalar 1))
    rw [add_scalar]; exact raw_bounds R hn .join (by simp)
  | pack i j =>
    change AtIdentity R (add (scl 1 (P i)) (scl 1 (P j)))
    rw [scl_one, scl_one]
    exact raw_bounds R hn (.pack i j) (by intro i' j' h; cases h; exact hb)
  | addLc f =>
    have hn2 : 2 ≤ n := by omega
    change AtIdentity R (add (scalar 1) (scl 1 ((ops R).lc f)))
    rw [scl_one, Spin.Mixed.lc_eq R hn2]
    obtain ⟨lo, hi⟩ := Spin.Mixed.corrector_range R (Spin.Mixed.raw_nonneg R hn2 f)
    constructor <;> intro u <;> rw [R.q_add, R.q_scalar]
    · have := R.zero_le_iff.mp lo u; have := N_nonneg u; grind
    · have h := hi u; rw [R.q_scalar] at h; grind

abbrev tensorRep (hn : 3 ≤ n) := concrete (by omega : 2 ≤ n)

theorem kraus_un (hn : 3 ≤ n) (a : Linear n) (ha : UnOK (.lin a)) :
    Kraus (tensorRep hn) ((unitAlg (tensorRep hn)).un (.lin a)) := by
  have h2 : 2 ≤ n := by omega
  cases a with
  | perm f => exact kraus_relabel h2 (f := f) ha
  | ellP i => exact kraus_ellP h2 i
  | dual =>
    change Kraus (tensorRep hn) (fun A => scl ((ops (tensorRep hn)).sigma).a (hat A))
    rw [Spin.Mixed.sigma_eq _ h2]
    exact (kraus_hat h2).scale (Rat.le_of_lt (Four.sigma_pos h2))
  | scaledQ i =>
    change Kraus (tensorRep hn) (fun A =>
      scl (inv ((ops (tensorRep hn)).sigma)).a (scalar (ellQ i A)))
    rw [Spin.Mixed.sigma_eq _ h2, inv_scalar]
    exact (kraus_ellQ h2 i).scale (Rat.le_of_lt (Rat.inv_pos.mpr (Four.sigma_pos h2)))

/-- All actual linear constructors, with no witness or estimate supplied by the caller. -/
theorem concrete_linear (hn : 3 ≤ n) : LinearRows (tensorRep hn) := by
  constructor
  · intro a ha
    obtain ⟨lo, hi⟩ := un_identity (tensorRep hn) hn a ha
    exact ⟨(kraus_un hn a ha).toSlots, lo, hi⟩
  · intro b hb
    obtain ⟨lo, hi⟩ := bin_identity (tensorRep hn) hn b hb
    exact ⟨(kraus_bin hn b).toSlots, lo, hi⟩

#print axioms un_identity
#print axioms bin_identity
#print axioms kraus_un
#print axioms concrete_linear

end CCV.Congruence
