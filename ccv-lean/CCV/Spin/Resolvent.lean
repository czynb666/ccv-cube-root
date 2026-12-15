import CCV.Spin.Margin

namespace CCV.Spin.Mixed

open CCV.Ball

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {A Y S : Mat n}

def shiftI (A : Mat n) : Mat n := add (scalar 1) A
def bounded (A : Mat n) : Mat n := inv (shiftI (inv A))

theorem shift_pd (ha : R.PD A) : R.PD (shiftI A) := R.add_pd (R.scalar_pd (by decide)) ha

theorem shift_lower (ha : R.PD A) : Lower (1/1) (R.op (shiftI A)) := by
  intro v
  rw [shiftI, R.q_add, R.q_scalar]; have := R.pd_psd ha v; grind

theorem shrink (ha : R.PD A) : R.LE (inv (shiftI A)) (inv A) := by
  apply R.inv_antitone ha (shift_pd R ha)
  intro v; rw [shiftI, R.q_add, R.q_scalar]; have := N_nonneg v; grind

theorem bounded_le (ha : R.PD A) : R.LE (bounded A) A := by
  have h := shrink R (R.inv_pd ha)
  rw [inv_inv (Rat.ne_of_gt (R.det_pos ha))] at h
  exact h

theorem resolvent (ha : R.PD A) (u : V) :
    q (R.op (bounded A)) u + q (R.op (inv (shiftI A))) u = N u := by
  let x := R.op (bounded A) u
  let v := R.op (inv A) x
  have he : addV x v = u := by
    have h := (R.inv_pair_of_pd (shift_pd R (R.inv_pd ha))).1 u
    rw [shiftI, R.op_add, R.op_one] at h
    exact h
  have e : R.op (shiftI A) v = u := by
    rw [shiftI, R.op_add, R.op_one, show R.op A v = x from (R.inv_pair_of_pd ha).1 x]
    apply R.ext; intro t; rw [ip_add_right, Rat.add_comm, ← ip_add_right, he]
  have eq : R.op (inv (shiftI A)) u = v :=
    (congrArg (R.op (inv (shiftI A))) e.symm).trans ((R.inv_pair_of_pd (shift_pd R ha)).2 v)
  change ip u x + ip u _ = N u
  rw [eq, ← ip_add_right, he]; rfl

theorem bounded_near {e : Rat} (he : 0 ≤ e) (hy : R.PD Y) (ha : R.PD A)
    (h : Near e (R.op Y) (R.op A)) : Near e (R.op (bounded Y)) (R.op (bounded A)) := by
  have hdiff : Near e (R.op (shiftI Y)) (R.op (shiftI A)) := by
    intro v
    rw [shiftI, shiftI, R.q_add, R.q_add]; have := h v; grind
  have hi := near_inverse (by decide : (0 : Rat) < 1) (by decide : (0 : Rat) < 1) he
    (shift_lower R hy) (shift_lower R ha) (R.op_sa _) (R.op_sa _)
    (R.inv_pair_of_pd (shift_pd R hy)).1 (R.inv_pair_of_pd (shift_pd R ha)).1 hdiff
  intro v
  have := hi v; have := resolvent R hy v; have := resolvent R ha v; grind

/-- Rational polarization on the two complementary summands. -/
private theorem cross {M : Mat n} (hp : PSD (R.op M)) (x y : V)
    (hx : q (R.op M) x ≤ N x) (hy : q (R.op M) y ≤ 1/65536 * N y) :
    -(1/256)*(N x + N y) ≤ 2 * ip x (R.op M y) ∧
    2 * ip x (R.op M y) ≤ 1/256*(N x + N y) := by
  have ht (a : Rat) : 0 ≤ q (R.op M) x + 2*a*ip x (R.op M y) + a*a*q (R.op M) y := by
    have h := hp (addV x (smulV a y))
    rw [R.q_addV, R.op_smulV, ip_smul_right,
      show q (R.op M) (smulV a y) = a*a*q (R.op M) y by
        rw [q, R.op_smulV, ip_smul_left, ip_smul_right, Rat.mul_assoc, q]] at h
    grind
  have := ht 256
  have := ht (-256)
  grind

theorem exact_signal (ha : R.PD A) (hs : jordan S S = S)
    (hp : Upper (1/65536) (R.op (compress S (inv A))))
    (hq : Upper (1/65536) (R.op (compress (sub (scalar 1) S) A))) :
    Near (257/65536) (R.op (bounded A)) (R.op S) := by
  intro u
  let x := R.op S u
  let y := R.op (sub (scalar 1) S) u
  have ex : q (R.op S) u = N x := by
    have e := R.q_jordan S S u; rw [hs] at e; exact e
  have ey : y = subV u x := by unfold y; rw [R.op_sub, R.op_one]
  have es : addV x y = u := by
    rw [ey]; apply R.ext; intro t; rw [ip_add_right, ip_sub_right]; grind
  have en : N x + N y = N u := by
    rw [ey, show N (subV u x) = N u - 2 * ip u x + N x by
      simp only [N, ip_sub_left, ip_sub_right, ip_symm x u]; grind]
    have ee : ip u x = N x := ex
    grind
  have p : q (R.op (inv A)) x ≤ 1/65536 * N u := by
    have e := hp u; rw [R.q_compress] at e; exact e
  have qy : q (R.op A) y ≤ 1/65536 * N y := by
    have hyy : R.op (sub (scalar 1) S) y = y := by
      have hxx : R.op S x = x := by unfold x; rw [← R.op_jordan_self, hs]
      rw [ey, R.op_sub, R.op_one, R.op_subV, hxx]
      apply R.ext; intro t; simp only [ip_sub_right]; unfold x; grind
    have e := hq y; rw [R.q_compress, hyy] at e; exact e
  have hps := R.pd_psd (R.inv_pd (shift_pd R (R.inv_pd ha)))
  have hyy := Rat.le_trans (bounded_le R ha y) qy
  have hxx := resolvent R ha x
  have hk := R.pd_psd (R.inv_pd (shift_pd R ha)) x
  have hxy := cross R (M := bounded A) hps x y (by grind) hyy
  have hy : 0 ≤ q (R.op (bounded A)) y := hps y
  have hxe := shrink R ha x
  have e := R.q_addV (bounded A) x y
  rw [es] at e
  have := N_nonneg x
  rw [ex]; grind

#print axioms resolvent
#print axioms bounded_near
#print axioms exact_signal

end CCV.Spin.Mixed
