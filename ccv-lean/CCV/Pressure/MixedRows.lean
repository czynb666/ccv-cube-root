import CCV.Pressure.Rows

namespace CCV.Pressure

open Model Lift Lean.Grind

variable {K : Type} [Field K] {N d : Nat}

private def unitRaw : Mixed.Form N → Option K
  | .meet => some ((1⁻¹ + 1⁻¹)⁻¹)
  | .join => some (1 + 1)
  | _ => none

/-- Coefficient evaluation on multiples of the identity. Unsupported row
types and missing operands have no value in this restricted algebra. -/
def coeffAlg (N : Nat) (R : K) : Alg (Mixed.lang N) (Option K) where
  src
    | .high => some R
    | .low => some R⁻¹
  un
    | .inv, some x => some x⁻¹
    | _, _ => none
  bin
    | .seed (.bit true), some x, some _ => some x
    | .seed (.plane .top), some x, some _ => some x
    | .add, some x, some y => some (x+y)
    | .addLc f, some x, some y => (unitRaw f).map fun t => x + y * (1 - (t + 1)⁻¹)
    | _, _, _ => none

private theorem pair_rows (R x y : K) (i j : Nat) (v : Nat → Option (Option K))
    (hx : v i = some (some x)) (hy : v j = some (some y)) :
    Block.eval (Mixed.compare i j) (coeffAlg N R) v =
      (some (some ((Matrix.boolean R).meet x y)), some (some ((Matrix.boolean R).join x y))) := by
  simp only [Mixed.compare, Mixed.out, Mixed.rawExpr, Block.eval, Expr.eval, hx, hy,
    Option.map_some, Option.bind_some, coeffAlg, unitRaw, Matrix.boolean, Matrix.booleanCorrect,
    Field.div_eq_mul_inv, Semiring.one_mul, CommSemiring.mul_comm R⁻¹]

private theorem mixed_interpret (R : K) (m : BGate → Gate N)
    (load : ∀ i v, Block.eval (Mixed.emit (fun _ => true) (m (.input i))) (coeffAlg N R) v =
      (some (some R), none))
    (cmp : ∀ i j, Mixed.emit (fun _ => true) (m (.cmp i j)) = Mixed.compare i j) :
    Interprets (Matrix.boolean R) R (fun _ => True) m (Mixed.emit (fun _ => true))
      (coeffAlg N R) some := by
  refine ⟨trivial,load,?_⟩
  intro i j v x y _ _ hx hy
  rw [cmp]
  exact ⟨trivial,trivial,pair_rows R x y i j v hx hy⟩

theorem mixed_boolean_rows (N d : Nat) (R : K) :
    (Mixed.net (fun _ => true) ((gates d).map (BGate.embed N))).sample (coeffAlg N R) (port d) =
      some (some (exactValue d (Matrix.boolean R) R)) := by
  obtain ⟨s,hs,_⟩ := boolean_execution d
  have tr := run_iff_trace.mp ((run_embed_some_iff N _ _ s).mpr hs)
  exact (mixed_interpret R (BGate.embed N) (fun _ _ => rfl) (fun _ _ => rfl)).sample d
    (Mixed.template N (fun _ => true)) tr

theorem mixed_plane_rows (N d : Nat) (R : K) :
    (Mixed.net (fun _ => true) (planeGates N d)).sample (coeffAlg N R) (port d) =
      some (some (exactValue d (Matrix.boolean R) R)) := by
  obtain ⟨s,hs,_⟩ := plane_execution N d
  exact (mixed_interpret R (planeGate N) (fun _ _ => rfl) (fun _ _ => rfl)).sample d
    (Mixed.template N (fun _ => true)) (run_iff_trace.mp hs)

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {R : K}

theorem plane_value_eq (n d : Nat) (hr : 1 < R) :
    planeValue d n R = Matrix.eye n (exactValue d (Matrix.boolean R) R) := by
  rw [planeValue, exactValue, Matrix.run_top n hr, exactValue, Matrix.run_boolean hr]

/-- The same public port sampled by all three flattened arithmetic DAGs. -/
theorem row_failure (N : Nat) (hd : 2 ≤ d) (hr : 1 < R) (cap : R ≤ 2^(d-1)) :
    ∃ x y : K,
      (Scalar.net (fun _ => true) (gates d)).sample (scalarAlg R) (port d) = some x ∧
      (Mixed.net (fun _ => true) ((gates d).map (BGate.embed N))).sample (coeffAlg N R) (port d) =
        some (some y) ∧
      (Mixed.net (fun _ => true) (planeGates N d)).sample (coeffAlg N R) (port d) = some (some y) ∧
      0 < x ∧ x < 1 ∧ Matrix.BooleanFailure y ∧
      planeValue d (2^N) R = Matrix.eye (2^N) y ∧ Matrix.PlaneFailure (Matrix.eye (2^N) y) := by
  obtain ⟨⟨hx,hx'⟩,hy,hm⟩ := exact_failure hd hr cap
  refine ⟨_,_,scalar_rows d hr,mixed_boolean_rows N d R,mixed_plane_rows N d R,
    hx,hx',hy,plane_value_eq _ _ hr,?_⟩
  rw [← plane_value_eq _ _ hr]
  exact hm _

#print axioms mixed_boolean_rows
#print axioms mixed_plane_rows
#print axioms row_failure

end CCV.Pressure
