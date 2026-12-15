import CCV.EngineCursor.Base

namespace CCV.EngineCursor
open BuildCursor Sharing

variable {α A : Type}

/-- A sequential trace with a constant footprint for one transition. -/
structure Layout (f : Nat → Build A) (next : Nat → A → Build A) (d : Nat) : Prop where
  succ : ∀ t, f (t+1) = seqB (f t) (next t)
  stride : ∀ t x b, (next t x b).size = d

variable {f : Nat → Build A} {next : Nat → A → Build A} {d : Nat}

theorem Layout.size (h : Layout f next d) (t b : Nat) :
    (f t b).size = (f 0 b).size + t*d := by
  induction t with
  | zero => rw [Nat.zero_mul, Nat.add_zero]
  | succ t ih =>
    rw [h.succ, Nat.succ_mul, ← Nat.add_assoc]
    simp only [seqB, ih, h.stride]

theorem Layout.prefix (h : Layout f next d) {b t k j : Nat} (ht : t ≤ k)
    (hj : j < (f t b).size) : (f k b).gate j = (f t b).gate j := by
  induction ht with
  | refl => rfl
  | @step k ht ih =>
    have lt : j < (f k b).size := by
      rw [h.size] at hj ⊢
      exact Nat.lt_of_lt_of_le hj (Nat.add_le_add_left (Nat.mul_le_mul_right d ht) _)
    rw [h.succ]
    simp only [seqB, ite_eq_left lt, ih]

theorem Layout.cell (h : Layout f next d) {b k j t s : Nat} (ht : t < k) (hs : s < d)
    (he : j = (f 0 b).size + t*d + s) :
    (f k b).gate j = (next t (f t b).out (b + (f 0 b).size + t*d)).gate s := by
  rw [← h.size] at he
  have lo : ¬ j < (f t b).size := by omega
  have hi : j < (f (t+1) b).size := by
    rw [h.succ]
    simp only [seqB, h.stride]
    omega
  rw [h.prefix ht hi, h.succ]
  simp only [seqB, ite_eq_right lo, show j - (f t b).size = s by omega]
  rw [h.size, Nat.add_assoc]

/-- `view b t` describes all output aliases after `t` transitions from base `b`.
    Both the final output and the input of the selected transition use this view. -/
def scan (k d : E) (seed : Plan α) (view : E → E → α) (step : E → α → Plan α) : Plan α :=
  fun b =>
    let c := seed b
    ⟨c.size + k*d, view b k, fun j r =>
      let u := j - c.size
      let t := u / d
      dispatch j c.size (c.emit j r)
        ((step t (view b t) (b + c.size + t*d)).emit (u%d) r)⟩

theorem scan_models {z i : Nat} {R : α → A → Prop} {k D : E} {seed : Plan α}
    {view : E → E → α} {step : E → α → Plan α}
    (h : Layout f next (val z i D)) (start : Models z i R seed (f 0))
    (snapshot : ∀ b t, R (view b t) (f (val z i t) (val z i b)).out)
    (advance : ∀ t, val z i t < val z i k → ∀ x X, R x X →
      Models z i R (step t x) (next (val z i t) X)) :
    Models z i R (scan k D seed view step) (f (val z i k)) := by
  intro b
  have sz := (start b).size
  refine ⟨?_, snapshot b k, ?_⟩
  · change val z i (seed b).size + val z i k * val z i D = _
    rw [h.size, sz]
  intro j r hi hj
  apply dispatch_spec
  · intro lt
    rw [sz] at lt
    rw [h.prefix (Nat.zero_le _) lt]
    exact (start b).gate j r hi lt
  intro le
  let u := j - (seed b).size
  let t := u / D
  have eu : val z i u = val z i j - val z i (seed b).size := rfl
  rw [h.size, ← sz] at hj
  have hu : val z i u < val z i k * val z i D := by omega
  obtain ⟨ht, hm, he, _⟩ := parB_decode (k := val z i k) (n := val z i D)
    (val z i (seed b).size) f (j := val z i u) hu
  have hj' : val z i j = (f 0 (val z i b)).size + val z i t * val z i D + val z i (u%D) := by
    rw [← sz, ← show val z i (seed b).size + val z i u =
      val z i (seed b).size + val z i t * val z i D + val z i (u%D) from he]
    omega
  rw [h.cell ht hm hj', ← sz]
  exact (advance t ht _ _ (snapshot b t) (b + (seed b).size + t*D)).gate (u%D) r hi
    (by rw [h.stride]; exact hm)

#print axioms Layout.cell
#print axioms scan_models

end CCV.EngineCursor
