import CCV.MixedSchedule.Base

namespace CCV.MixedSchedule

open Ball Spin Model
open Spin.Coordinates (decode)
open Lift.Mixed (net)
open Slots.Mix (Node Schedule Stage iterate scale spent)
open CCV.Congruence (tensorRep Window)

variable {P a i j : Nat} {x : Nat → Bool} {gs : List (Gate (a+1))} {s : Store (Val (a+1))}

theorem rows_le_pad (x : Nat → Bool) (hlen : gs.length = P) :
    (net x gs).rows.length ≤ pad P := by
  exact Nat.le_trans (Lift.Mixed.row_bound x gs) (by rw [hlen]; exact Nat.le_max_right _ _)

private theorem covering (x : Nat → Bool) (hlen : gs.length = P) :
    (net x gs).rows.length + (a+1) + stages P + 8 ≤ 2^(ell P (a+1)) := by
  have hw : (net x gs).rows.length ≤ coords P (a+1) :=
    Nat.le_trans (rows_le_pad x hlen) (Nat.le_mul_of_pos_right _ (Nat.succ_pos a))
  exact Nat.le_trans (by omega : _ ≤ coords P (a+1) + (a+1) + stages P + 8)
    (Series.rounds_cover _)

private theorem truncation (P N : Nat) : bits P N ≤ degree P N + 1 := by
  rw [degree, Nat.sub_add_cancel (Nat.two_pow_pos _)]
  exact Series.rounds_cover _

variable (hn : 3 ≤ a+1)

/-- One dyadic schedule for every accepted network of the given record count. -/
theorem schedule (hlen : gs.length = P) (ok : run x gs = some s) :
    Schedule hn (net x gs).rows (degree P (a+1)) (grid P (a+1)) (stages P) :=
  Schedule.dyadic (Lift.Mixed.wiring ok).1 (Congruence.slots_legal hn ok)
    (Congruence.unit_spectra hn ok) (covering x hlen) (Nat.le_refl _) (truncation P (a+1))

theorem iteration (hlen : gs.length = P) (ok : run x gs = some s) (hj : j ≤ stages P) :
    Stage hn (scale j) (net x gs).rows
      (iterate hn (net x gs).rows (degree P (a+1)) (grid P (a+1)) j)
      (degree P (a+1)) (grid P (a+1)) (2^(stages P + 2)) (spent a (grid P (a+1)) (stages P) j) :=
  (schedule hn hlen ok).stage hj

/-- The initial table is independent of the assignment, including absent rows. -/
theorem iterate_boot (P : Nat) (ok : run x gs = some s) (i : Nat) :
    iterate hn (net x gs).rows (degree P (a+1)) (grid P (a+1)) 0 i =
      rounded P ((Congruence.Boot.table hn gs)[i]?.join) := by
  rw [← Congruence.Boot.table_eq hn ok]
  rfl

/-- The center chain gives the tighter factor 3 even at the final saved state. -/
theorem stage_window {hn : 3 ≤ a+1} {rs : List (Node (a+1))} {y : Nat → Coordinates.Data a}
    {L g : Nat} {r D e : Rat} (t : Stage hn r rs y L g D e) (hi : i < rs.length) :
    Window (tensorRep hn) (3*D) (decode (y i)) := by
  have b := t.budget
  have hs := (t.common hi).center.sound b.pos b.err b.depth
  rw [Slots.Mix.saved hn r y L t.topo hi] at hs
  have hl := (rate_bounds .center b.pos b.err b.depth).1
  have hx := t.spectra i hi
  exact ⟨hs.endpoint_lower b.pos hl hx.1, hs.endpoint_upper b.pos hl hx.2⟩

theorem iterate_window (hlen : gs.length = P) (ok : run x gs = some s) (hj : j ≤ stages P)
    (hi : i < (net x gs).rows.length) :
    Window (tensorRep hn) (3*2^(stages P + 2))
      (decode (iterate hn (net x gs).rows (degree P (a+1)) (grid P (a+1)) j i)) :=
  stage_window (iteration hn hlen ok hj) hi

theorem iterate_inverse (hlen : gs.length = P) (ok : run x gs = some s) (hj : j ≤ stages P)
    (hi : i < (net x gs).rows.length) :
    let A := decode (iterate hn (net x gs).rows (degree P (a+1)) (grid P (a+1)) j i)
    let T := tensorRep hn
    T.PD A ∧ InvPair (T.op A) (T.op (inv A)) ∧ Window T (3*2^(stages P + 2)) (inv A) := by
  have w := iterate_window hn hlen ok hj hi
  have hp : (0 : Rat) < 3*2^(stages P + 2) := Rat.mul_pos (by decide) (Rat.pow_pos (by decide))
  exact ⟨w.pd hp, (tensorRep hn).inv_pair_of_pd (w.pd hp), w.inverse hp⟩

private theorem error_bound {hn : 3 ≤ a+1} {rs : List (Node (a+1))} {L g h : Nat}
    (H : Schedule hn rs L g h) (hj : j ≤ h) :
    2*(rs.length : Rat)*(2^(h+2))^2*spent a g h j ≤ 1/32 := by
  have hc := (H.budget (Nat.zero_le h)).err
  rw [spent, show ((0+1 : Nat) : Rat) = 1 by decide +kernel, Rat.one_mul] at hc
  have hm : spent a g h j ≤ spent a g h h :=
    Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.succ_le_succ hj)) hc
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hm (Rat.mul_nonneg
    (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (Rat.pow_nonneg (Rat.pow_nonneg (by decide)))))
  have := H.prec.final
  unfold spent Slots.charge
  grind

/-- All saved scales are accurate against their own exact forward sweep. -/
theorem iterate_accurate (hlen : gs.length = P) (ok : run x gs = some s) (hj : j ≤ stages P)
    (hi : i < (net x gs).rows.length) :
    Accurate hn (Congruence.exactRow hn x gs (scale j) i)
      (decode (iterate hn (net x gs).rows (degree P (a+1)) (grid P (a+1)) j i)) := by
  rw [← Congruence.slots_value hn ok _ hi]
  exact ⟨(iterate_inverse hn hlen ok hj hi).1,
    ((iteration hn hlen ok hj).center hi).mono (error_bound (schedule hn hlen ok) hj)⟩

theorem all_accurate (hlen : gs.length = P) (ok : run x gs = some s)
    (hi : i < (net x gs).rows.length) :
    Accurate hn (Congruence.exactRow hn x gs (radius (Capacity.blocks P)) i)
      (decode (iterate hn (net x gs).rows (degree P (a+1)) (grid P (a+1)) (stages P) i)) :=
  iterate_accurate hn hlen ok (Nat.le_refl _) hi

/-- The paid count is bounded in the proof only. The observer runs `stages P` steps. -/
theorem iterate_readout (hlen : gs.length = P) (ok : run x gs = some s) :
    Lift.Mixed.observe (model hn) x gs
      (Slots.Mix.observed hn (net x gs).rows (degree P (a+1)) (grid P (a+1)) (stages P)) = s.out :=
  Slots.Mix.readout hn (Capacity.blocks_pos P) ok
    (Nat.le_trans List.countP_le_length
      (Nat.le_trans (Nat.le_of_eq hlen) (Nat.le_of_lt (Capacity.blocks_spec P).1)))
    (Congruence.slots_legal hn ok) (Congruence.unit_spectra hn ok)
    (covering x hlen) (Nat.le_refl _) (truncation P (a+1))

#print axioms rows_le_pad
#print axioms schedule
#print axioms iteration
#print axioms iterate_boot
#print axioms stage_window
#print axioms iterate_window
#print axioms iterate_inverse
#print axioms iterate_accurate
#print axioms all_accurate
#print axioms iterate_readout

end CCV.MixedSchedule
