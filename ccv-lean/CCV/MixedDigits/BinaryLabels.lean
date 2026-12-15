import CCV.MixedDigits.BinaryMatrix

namespace CCV.MixedDigits.BMat
open MixedCoefficients Lift.Mixed Model
variable {n j : Nat}

def projector (i : Fin n) : BMat n := ⟨.half, fun a => .mul .half (.normal i a)⟩

def proj : Val n → BMat n
  | .bit false | .plane .bot => scalar .zero
  | .bit true | .plane .top => scalar .one
  | .plane (.atom i) => projector i

def rawUnit : Form n → BMat n
  | .neg | .splitP _ => scalar .one
  | .meet => scalar (.inv .two)
  | .join => scalar .two
  | .dual => scalar .sigma
  | .splitQ _ => scalar (.inv .sigma)
  | .pack i l => add (projector i) (projector l)

def lc (f : Form n) : BMat n := sub (scalar .one) (inv (add (rawUnit f) (scalar .one)))

theorem eval_projector (j : Nat) (i : Fin n) : (projector i).eval j = mP i := by
  simp only [eval, projector, mP, Term.eval, Term.eval_half, Term.eval_normal]

theorem eval_proj (j : Nat) (v : Val n) : (proj v).eval j = mproj v := by
  rcases v with (_ | _) | (_ | i | _) <;> first | rfl | exact eval_projector j i

theorem eval_rawUnit (j : Nat) (f : Form n) : (rawUnit f).eval j = mrawUnit f := by
  cases f with
  | pack i l => rw [rawUnit, mrawUnit, eval_add, eval_projector, eval_projector]
  | _ => rfl

theorem eval_lc (j : Nat) (f : Form n) : (lc f).eval j = mlc f := by
  rw [lc, eval_sub, eval_inv, eval_add, eval_rawUnit]; rfl

theorem valid_projector (j : Nat) (i : Fin n) : Valid j 5 (projector i) :=
  ⟨(Term.valid_half n j).mono (by decide),
   fun a => .mul ((Term.valid_half n j).mono (by decide)) (Term.valid_normal j i a)⟩

theorem valid_proj (j : Nat) (v : Val n) : Valid j 5 (proj v) := by
  rcases v with (_ | _) | (_ | i | _)
  · exact .scalar .zero
  · exact .scalar .one
  · exact .scalar .zero
  · exact valid_projector j i
  · exact .scalar .one

theorem valid_rawUnit (hn : 3 ≤ n) (j : Nat) (f : Form n) : Valid j 6 (rawUnit f) := by
  cases f with
  | neg | splitP => exact .scalar .one
  | meet =>
    exact .scalar (.inv ((Term.valid_two n j).mono (by decide)) (by rw [Term.eval_two]; decide))
  | join => exact .scalar ((Term.valid_two n j).mono (by decide))
  | dual => exact .scalar ((Term.valid_sigma hn j).mono (by decide))
  | splitQ =>
    exact .scalar (.inv (Term.valid_sigma hn j) (by rw [Term.eval_sigma]; exact Term.sigma_pos hn))
  | pack i l => exact (valid_projector j i).add (valid_projector j l)

/-- No disjointness of packing labels is needed: adding the identity suffices. -/
theorem raw_det_pos (hn : 3 ≤ n) (f : Form n) :
    0 < (mdet (madd (mrawUnit f) (mscalar fone))).num := by
  let R := Slots.Mix.rep hn
  apply ((good_rawUnit f).add (MGood.scalar (Good.one 0))).det.num_pos
  apply R.det_pos
  have commute : Spin.add (Spin.Mixed.rawUnit f) (Spin.scalar 1) =
      Spin.add (Spin.scalar 1) (Spin.Mixed.rawUnit f) :=
    Spin.Mat.ext (Rat.add_comm ..) (fun _ => Rat.add_comm ..)
  rw [commute]
  exact R.add_nonneg (R.scalar_pd (by decide)) (Spin.Mixed.raw_nonneg R (by omega) f)

theorem valid_lc (hn : 3 ≤ n) (j : Nat) (f : Form n) : Valid j 18 (lc f) := by
  have hx := (valid_rawUnit hn j f).add (.scalar .one)
  refine Valid.sub (.scalar .one) (hx.inv hn ?_)
  rw [eval_add, eval_rawUnit]
  exact raw_det_pos hn f

def bin (o : Binary n) (X Y : BMat n) : BMat n :=
  match o with
  | .seed v => add (scl X.a (proj v)) (scl Y.a (sub (scalar .one) (proj v)))
  | .add => add X Y
  | .pack i l => add (scl X.a (projector i)) (scl Y.a (projector l))
  | .addLc f => add X (scl Y.a (lc f))

theorem eval_bin (j : Nat) (o : Binary n) (X Y : BMat n) :
    (bin o X Y).eval j = mbin o (X.eval j) (Y.eval j) := by
  cases o <;> simp only [bin, mbin, eval_add, eval_scl, eval_sub, eval_proj, eval_projector,
    eval_lc, eval_scalar] <;> rfl

theorem valid_bin (hn : 3 ≤ n) (o : Binary n) {X Y : BMat n}
    (hx : Valid j 18 X) (hy : Valid j 18 Y) : Valid j 20 (bin o X Y) := by
  cases o with
  | seed v =>
    have hs := valid_proj j v
    have hc := (Valid.scalar .one).sub hs
    exact ((hs.mono (H := 18) (by decide)).scl hx.a).add ((hc.mono (by decide)).scl hy.a)
  | add => exact (hx.add hy).mono (by decide)
  | pack i l =>
    have hp (a : Fin n) : Valid j 18 (projector a) := (valid_projector j a).mono (by decide)
    exact ((hp i).scl hx.a).add ((hp l).scl hy.a)
  | addLc f => exact (hx.mono (H := 19) (by decide)).add ((valid_lc hn j f).scl hy.a)

#print axioms raw_det_pos
#print axioms eval_lc
#print axioms valid_lc
#print axioms eval_bin
#print axioms valid_bin

end CCV.MixedDigits.BMat
