import CCV.Registers.Language

namespace CCV.Registers

open CCV.Replay

variable {d n w w' : Nat} {s t : Bank d} {a : Stmt d} {x y : Arg d} {j : Fin d}

@[simp] theorem put_at (s : Bank d) (j : Fin d) (v : Nat) : put s j v j = v := by simp [put]

@[simp] theorem put_away {i j : Fin d} (h : i ≠ j) (s : Bank d) (v : Nat) :
    put s j v i = s i := by simp [put, h]

theorem Fits.put {v : Nat} (hs : Fits w s) (j : Fin d) (hv : v < 2^w) :
    Fits w (Registers.put s j v) := by
  intro i
  unfold Registers.put
  split
  · exact hv
  · exact hs i

theorem Fits.start {i : Nat} (j : Fin d) (hi : i < 2^w) : Fits w (Registers.start j i) :=
  Fits.put (s := fun _ => 0) (fun _ => Nat.two_pow_pos _) j hi

theorem Fits.arg (hs : Fits w s) (hn : n < 2^w) (x : Arg d) : x.val n s < 2^w := by
  cases x with
  | zero => exact Nat.two_pow_pos _
  | param => exact hn
  | reg i => exact hs i

theorem Runs.trans_eq {u : Bank d} (h : Runs n w a s t) (e : t = u) : Runs n w a s u :=
  e ▸ h

theorem Runs.fits (h : Runs n w a s t) (hn : n < 2^w) (hs : Fits w s) : Fits w t := by
  induction h with
  | skip | stop => exact hs
  | add h => exact hs.put _ h
  | @sub _ j x _ _ => exact hs.put j (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hs.arg hn x))
  | yes _ _ ih | no _ _ ih => exact ih hs
  | seq _ _ ih ik | more _ _ _ ih ik => exact ik (ih hs)

theorem Runs.widen (h : Runs n w a s t) (hw : w ≤ w') : Runs n w' a s t := by
  induction h with
  | skip => exact .skip
  | add h => exact .add (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hw))
  | sub => exact .sub
  | seq _ _ ih ik => exact .seq ih ik
  | yes h _ ih => exact .yes h ih
  | no h _ ih => exact .no h ih
  | stop h => exact .stop h
  | more h _ _ ih ik => exact .more h ih ik

theorem Yields.widen {b : Query d} {g : Gate} (h : Yields n w b s g) (hw : w ≤ w') :
    Yields n w' b s g := by
  induction h with
  | lit => exact .lit
  | inp => exact .inp
  | bin => exact .bin
  | pre h _ ih => exact .pre (h.widen hw) ih
  | yes h _ ih => exact .yes h ih
  | no h _ ih => exact .no h ih

theorem Runs.set (j : Fin d) (hx : x.val n s < 2^w) :
    Runs n w (.set j x) s (put s j (x.val n s)) := .add hx

theorem Runs.inc (h : s j + 1 < 2^w) : Runs n w (.inc j) s (put s j (s j + 1)) := .add h

theorem Runs.dec (j : Fin d) (s : Bank d) : Runs n w (.dec j) s (put s j (s j - 1)) := .sub

/-- A natural variant is a proof device only, never an extra machine register. -/
theorem Runs.variant (P : Bank d → Prop) (rank : Bank d → Nat) (hs : P s)
    (step : ∀ u, P u → x.val n u < y.val n u →
      ∃ v, Runs n w a u v ∧ P v ∧ rank v < rank u) :
    ∃ t, Runs n w (.loop x y a) s t ∧ P t ∧ y.val n t ≤ x.val n t := by
  suffices ∀ k u, rank u = k → P u →
      ∃ t, Runs n w (.loop x y a) u t ∧ P t ∧ y.val n t ≤ x.val n t from this _ s rfl hs
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rintro u rfl hu
    by_cases he : x.val n u < y.val n u
    · obtain ⟨v, hv, pv, lt⟩ := step u hu he
      obtain ⟨z, hz, pz⟩ := ih _ lt v rfl pv
      exact ⟨z, .more he hv hz, pz⟩
    · exact ⟨u, .stop (Nat.le_of_not_lt he), hu, Nat.le_of_not_lt he⟩

def Stmt.down (j : Fin d) (body : Stmt d) : Stmt d := .loop .zero (.reg j) (.seq (.dec j) body)

/-- A fixed body sees the counter values `m-1,...,0`. The rest of the bank
    may change, and the body may itself contain loops. -/
theorem Runs.down (j : Fin d) (A : Nat → Bank d) {m : Nat} (counter : ∀ i, i ≤ m → A i j = i)
    (body : ∀ i, i < m → Runs n w a (put (A (i+1)) j i) (A i)) :
    Runs n w (.down j a) (A m) (A 0) := by
  induction m with
  | zero => exact .stop (Nat.le_of_eq (counter 0 (Nat.le_refl _)))
  | succ m ih =>
    have hx := counter _ (Nat.le_refl (m+1))
    have h := Runs.dec (n := n) (w := w) j (A (m+1))
    rw [hx, Nat.add_sub_cancel] at h
    exact .more (show 0 < A (m+1) j by omega) (.seq h (body m (Nat.lt_succ_self _)))
      (ih (fun i hi => counter i (by omega)) (fun i hi => body i (by omega)))

#print axioms Runs.fits
#print axioms Runs.variant
#print axioms Runs.down
#print axioms Yields.widen

end CCV.Registers
