import CCV.HistoryVerifier.ClockTally

namespace CCV.HistoryVerifier.Clock
open CCV.Replay CCV.Generator.Count

variable {g : Gen} {p addr bits : List Bool} {r : List Unit} {B U : Nat}

private theorem seed_count (count : List Bool) (k : Nat) (hb : r.length + count.length + k ≤ B) :
    Run (step g) (cost g) B (.seed p addr [] r count (List.replicate k true))
      (.feed p addr [] r (List.replicate (count.length + k) true)) := by
  induction count generalizing k with
  | nil =>
    rw [List.length_nil, Nat.zero_add]
    exact .single rfl (by simp [cost] at *; omega) (by simp [cost] at *; omega)
  | cons _ count ih =>
    have h := ih (k + 1) (by simp at *; omega)
    rw [List.length_cons, show count.length + 1 + k = count.length + (k+1) by omega]
    exact .cons rfl (by simp [cost] at *; omega) h

private theorem seed_room (count : List Bool) (u v k : Nat)
    (hb : u + v + count.length + 2 * u + k ≤ B) :
    Run (step g) (cost g) B
      (.seed p addr (List.replicate u ()) (List.replicate v ()) count (List.replicate k true))
      (.feed p addr [] (List.replicate (u + v) ()) (List.replicate (count.length + (2*u+k)) true)) := by
  induction u generalizing v k with
  | zero =>
    simpa using seed_count (g := g) (p := p) (addr := addr) (B := B)
      (r := List.replicate v ()) count k (by simp at *; omega)
  | succ u ih =>
    have h := ih (v + 1) (k + 2) (by omega)
    rw [show u+1+v = u+(v+1) by omega, show 2*(u+1)+k = 2*u+(k+2) by omega]
    exact .cons rfl (by simp [cost]; omega) h

/-- The initialized all-ones timer is produced by local pushes. The large
    number `2^w-1` occurs only in this semantic description. -/
theorem boot (g : Gen) (p addr : List Bool) (U : Nat) :
    let w := width g p U
    Run (step g) (cost g) (U + w) (initial g p addr U)
      (.feed p addr [] (List.replicate U ()) (word w (2 ^ w - 1))) := by
  intro w
  have hw : w = 2*U + sizeBits p.length + sizeBits g.states + 3 := width_eq _ _ _
  obtain ⟨count, hc, ht⟩ := tally_run (g := g) (p := p) (addr := addr)
    (r := List.replicate U ()) (B := U + w) p [false, true] 0 (by simp) rfl rfl
    (by simp; omega)
  have hs := seed_room (g := g) (p := p) (addr := addr) (B := U + w) count U 0
    (sizeBits g.states + 3) (by omega)
  rw [show count.length + (2*U+(sizeBits g.states+3)) = w by omega] at hs
  rw [word_max, block, List.append_nil]
  exact ht.trans hs

private theorem restore_addr (rev a : List Bool)
    (hb : a.length + rev.length + r.length + bits.length ≤ B) :
    Run (step g) (cost g) B (.load p rev a r bits)
      (.test (g.start p none (rev.reverse ++ a)) r bits) := by
  induction rev generalizing a with
  | nil => exact .single rfl hb hb
  | cons v rev ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [List.length_cons] at hb
    exact .cons rfl hb (ih (v :: a) (by rw [List.length_cons]; omega))

theorem load_addr (src rev : List Bool) (u : Nat) (hu : src.length ≤ u)
    (hb : rev.length + u + bits.length ≤ B) :
    Run (step g) (cost g) B (.feed p src rev (List.replicate u ()) bits)
      (.test (g.start p none (rev.reverse ++ src)) (List.replicate (u - src.length) ()) bits) := by
  induction src generalizing rev u with
  | nil =>
    exact .cons rfl (by rw [cost, List.length_replicate]; exact hb)
      (restore_addr rev [] (by simpa only [List.length_nil, Nat.zero_add,
        Nat.sub_zero, List.length_replicate] using hb))
  | cons v src ih =>
    rw [List.length_cons] at hu
    cases u with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hu)
    | succ u =>
      have h := ih (v :: rev) u (Nat.le_of_succ_le_succ hu) (by rw [List.length_cons]; omega)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
      rw [List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact .cons rfl (by rw [cost, List.length_replicate]; exact hb) h

/-- An oversized request is rejected upon finding the first unchargeable bit,
    without materializing the rest of the request or its length. -/
theorem reject_addr (src rev : List Bool) (hu : r.length < src.length)
    (hb : rev.length + r.length + bits.length ≤ B) :
    Run (step g) (cost g) B (.feed p src rev r bits) (final g none) := by
  induction src generalizing rev r with
  | nil => simp at hu
  | cons v src ih =>
    cases r with
    | nil => exact .single rfl hb (Nat.zero_le _)
    | cons _ r =>
      exact .cons rfl hb (ih (v :: rev) (Nat.lt_of_succ_lt_succ hu) (by simp at *; omega))

#print axioms boot
#print axioms load_addr
#print axioms reject_addr

end CCV.HistoryVerifier.Clock
