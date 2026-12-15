import CCV.MixedProbe.Base

namespace CCV.MixedProbe

open Words Sharing MixedInput Encoding.Extra.Mixed

variable {m n N d : Nat} {b : Data m n N} {ρ : Env}

def imageField {N : Nat} (i : Nat) (x : Fin N) := x.val + 5 + (N+5)*i

theorem imageField_lt (i : Fin n) (x : Fin N) : imageField i x < (N+5)*n := by
  have h := Nat.mul_le_mul_left (N+5) i.isLt
  rw [Nat.mul_succ] at h
  unfold imageField
  omega

/-- Five scalar header fields and exactly two fixed image words. All the
    selectors in the continuation still see the unmodified panel. -/
def readWords (m n i : Nat) (x y : Fin N) (f : Record N → Nat → Nat → Expr) : Expr :=
  header m n N i fun r =>
    mux m (size m n N) (imageField i x) fun s =>
    mux m (size m n N) (imageField i y) (f r s)

theorem readWords_eval (h : Matches b ρ) (i : Fin n) (x y : Fin N)
    (f : Record N → Nat → Nat → Expr) :
    (readWords m n i x y f).eval ρ =
      (f (blank (record b i)) ((record b i).images x) ((record b i).images y)).eval ρ := by
  rw [readWords, h.eval_header i, h.eval_mux (imageField_lt i x), h.eval_mux (imageField_lt i y)]
  rfl

theorem readWords_depth (m n i : Nat) (x y : Fin N) {f : Record N → Nat → Nat → Expr}
    (hf : ∀ r s t, (f r s t).depth ≤ d) :
    (readWords m n i x y f).depth ≤ d + (14 * size m n N + 14) := by
  let w := size m n N
  rw [readWords, show d + (14*w+14) = d + (2*w+2) + (2*w+2) + (10*w+10) by omega]
  apply depth_header
  intro r
  apply depth_mux
  intro s
  exact depth_mux _ _ _ (hf r s)

#print axioms readWords_eval
#print axioms readWords_depth

end CCV.MixedProbe
