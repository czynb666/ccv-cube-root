import CCV.MixedInput.Base

namespace CCV.MixedInput
open Model Words Sharing Encoding.Extra Encoding.Extra.Mixed

variable {m n N : Nat} {b : Data m n N} {ρ : Env}

theorem depth_isolate (m n N : Nat) (e : Expr) :
    (isolate m n N e).depth = e.depth := Encoding.Circuit.clip_depth _ _

theorem Matches.eval_isolate (a : Matches b ρ) (e : Expr) :
    (isolate m n N e).eval ρ = e.eval b.env := by
  have he : RowLayout.truncate (inputs m n N) ρ = b.env := by
    funext j
    rw [RowLayout.truncate]
    split
    · exact a j ‹_›
    next h =>
      unfold inputs at h
      simp [Tape.env, Encoding.Extra.extend, h]
  rw [isolate, RowLayout.clip_val, he]

theorem Matches.eval_field (a : Matches b ρ) {j : Nat} (hj : j < (N+5)*n) (u : Nat) :
    (fieldEq m (size m n N) j u).eval ρ = true ↔ b.field j = u := by
  rw [fieldEq, Encoding.eval_eqBits]
  have e : val ρ (size m n N) (fieldWord m (size m n N) j) = b.field j :=
    val_congr (fun _ hi => a _ (field_bound hj hi))
  exact iff_of_eq (congrArg (· = u) e)

theorem Matches.eval_mux (a : Matches b ρ) {j : Nat} (hj : j < (N+5)*n) (f : Nat → Expr) :
    (mux m (size m n N) j f).eval ρ = (f (b.field j)).eval ρ := by
  apply Bool.eq_iff_iff.mpr
  simp only [mux, Encoding.eval_anyTree, Expr.eval, Bool.and_eq_true, a.eval_field hj]
  exact ⟨fun ⟨_, _, he, hv⟩ => he.symm ▸ hv, fun hv => ⟨_, val_lt _ _ _, rfl, hv⟩⟩

/-- The five selectors read only the original tape; the selected branch can
    also refer to shared results of earlier layers. -/
theorem Matches.eval_header (a : Matches b ρ) (i : Fin n) (f : Record N → Expr) :
    (header m n N i.val f).eval ρ = (f (blank (record b i))).eval ρ := by
  have h (j : Nat) (hj : j < 5) : j + (N+5)*i.val < (N+5)*n := by
    have := Nat.mul_le_mul_left (N+5) i.isLt
    rw [Nat.mul_succ] at this
    omega
  simp only [header, a.eval_mux (h 0 (by decide)), a.eval_mux (h 1 (by decide)),
    a.eval_mux (h 2 (by decide)), a.eval_mux (h 3 (by decide)), a.eval_mux (h 4 (by decide))]
  rfl

theorem input_eq (b : Data m n N) : inputEnv (List.ofFn b.bits) = b.env := by
  funext i
  by_cases h : i < m + size m n N * ((N+5)*n) <;>
    simp [inputEnv, Tape.env, Encoding.Extra.extend, h]

#print axioms Matches.eval_header
#print axioms Matches.eval_isolate
#print axioms input_eq

end CCV.MixedInput
