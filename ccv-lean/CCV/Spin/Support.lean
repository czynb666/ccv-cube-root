import CCV.Spin.Pseudo

namespace CCV.Spin

open CCV.Ball

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {S A B : Mat n}

/-- An orthogonal projection with exactly the range of the PSD certificate.
    Neither a pseudoinverse nor an order-transfer conclusion is part of this test. -/
structure Rep.Supported (S A : Mat n) : Prop where
  psd : PSD (R.op A)
  proj : jordan S S = S
  image : ∀ u, R.op S u = u ↔ ∃ v, R.op A v = u

theorem Rep.support_pinv (hn : 2 ≤ n) (h : R.Supported S A) :
    (∀ u, R.op A (R.op (pinv A) u) = R.op S u) ∧
    (∀ u, R.op S (R.op (pinv A) u) = R.op (pinv A) u) := by
  have e (u : V) : R.op A (R.op S u) = R.op A u := by
    apply R.ext; intro t
    rw [R.op_sa A, R.op_sa S, (h.image (R.op A t)).mpr ⟨t, rfl⟩, R.op_sa A t u]
  constructor
  · intro u
    have hs : R.op S (R.op S u) = R.op S u := by rw [← R.op_jordan_self, h.proj]
    obtain ⟨v, hv⟩ := (h.image _).mp hs
    rw [R.pinv_comm, ← e u, ← hv, ← R.pinv_comm A (R.op A v), R.pinv_cancel hn]
  · intro u
    apply (h.image _).mpr
    refine ⟨R.op (pinv A) (R.op (pinv A) u), ?_⟩
    have hc := R.pinv_cancel hn (pinv A) u
    rw [pinv_pinv hn] at hc
    rw [R.pinv_comm A (R.op (pinv A) u), hc]

theorem Rep.support_full (hn : 2 ≤ n) : R.Supported (scalar 1) A ↔ R.PD A := by
  constructor
  · intro h
    have hi := (R.support_pinv hn h).1
    have hd : det A ≠ 0 := R.det_ne_of_right_inverse (X := R.op (pinv A))
      (fun u => (hi u).trans (R.op_one u))
    have ha : A.a ≠ 0 := by
      intro he
      have hq := R.q_norm_identity A R.f
      rw [R.unit, he] at hq
      have := N_nonneg (R.op A R.f)
      have := R.det_nonneg h.psd
      grind
    have hp := R.psd_iff.mp h.psd
    exact R.pd_of_pos (by grind) (by grind)
  · intro h
    refine ⟨R.pd_psd h, ?_, fun u => ⟨fun _ => ⟨_, (R.inv_pair_of_pd h).1 u⟩,
      fun _ => R.op_one u⟩⟩
    rw [← compress_I, compress_one]

theorem Rep.support_zero : R.Supported (scalar 0) (scalar 0) := by
  refine ⟨R.zero_le_iff.mp (R.le_refl _), ?_, ?_⟩
  · rw [← compress_I, compress_zero]
  · intro u
    refine ⟨fun h => ⟨u, h⟩, ?_⟩
    rintro ⟨v, rfl⟩; rw [← R.op_jordan_self, ← compress_I, compress_zero]

theorem Rep.support_projector (hp : jordan S S = S) {t : Rat} (ht : 0 < t) :
    R.Supported S (scl t S) := by
  have sq (u : V) : R.op S (R.op S u) = R.op S u := by rw [← R.op_jordan_self, hp]
  refine ⟨?_, hp, ?_⟩
  · intro u
    have e := R.q_jordan S S u
    rw [hp] at e
    rw [R.q_scl, e]
    exact Rat.mul_nonneg (Rat.le_of_lt ht) (ip_nonneg _)
  · intro u
    constructor
    · intro he
      refine ⟨smulV t⁻¹ u, ?_⟩
      rw [R.op_scl, R.op_smulV, he]
      apply R.ext; intro w
      rw [ip_smul_right, ip_smul_right, ← Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt ht),
        Rat.one_mul]
    · rintro ⟨v, rfl⟩
      rw [R.op_scl, R.op_smulV, sq]

theorem Rep.uncompress_support (hn : 2 ≤ n) (ha : R.PD A) {t : Rat} (ht : 0 < t)
    (hb : R.Supported S B) :
    R.LE (compress S (inv A)) (scl t B) ↔ R.LE (scl t⁻¹ (pinv B)) A :=
  R.uncompress ha ht hb.psd (R.support_pinv hn hb).1 (R.support_pinv hn hb).2

#print axioms Rep.support_pinv
#print axioms Rep.support_full
#print axioms Rep.support_zero
#print axioms Rep.support_projector
#print axioms Rep.uncompress_support

end CCV.Spin
