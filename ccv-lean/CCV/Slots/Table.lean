import CCV.Slots.Defect
import CCV.Spin.Coordinates
import CCV.Spin.Continuation
import CCV.Ball.Main

namespace CCV.Slots

open CCV.Ball CCV.Spin CCV.Spin.Coordinates

/-- L+1 ordinary coefficients, each with one scalar and m free coordinates.
    The endpoint used by the proof is deliberately not stored here. -/
abbrev Table (L m : Nat) := Fin (L+1) → Data m

variable {L m j b g : Nat} {V : Type} [Space V] {D e : Rat}
    {R : Rep (m+1) V} {X s : Mat (m+1)} {a : Table L m}

namespace Table

def coeff (a : Table L m) (k : Nat) : Mat (m+1) :=
  if h : k ≤ L then decode (a ⟨k, Nat.lt_succ_of_le h⟩) else scalar 0

def pack (L : Nat) (C : Nat → Mat (m+1)) : Table L m := fun i => encode (C i.val)

def freeze (a : Table L m) (y : Data m) : Table L m := fun i => if i.val = 0 then y else a i

def defect (a : Table L m) (y : Data m) := sub (decode y) (a.coeff 0)

def value (a : Table L m) := Spin.eval a.coeff (L+1)

def next (g : Nat) (a : Table L m) : Data m := encode (Grid.rounded g a.value)

theorem next_eq (g : Nat) (a : Table L m) : decode (next g a) = Grid.rounded g a.value :=
  recover (Grid.rounded_centered ..)

theorem coeff_in (a : Table L m) {k : Nat} (hk : k ≤ L) :
    a.coeff k = decode (a ⟨k, Nat.lt_succ_of_le hk⟩) := by
  simp only [coeff, dite_eq_left hk]

theorem coeff_centered (a : Table L m) (k : Nat) : Centered (a.coeff k) := by
  unfold coeff; split
  · exact centered _
  · exact centered_scalar _

theorem value_centered (a : Table L m) : Centered a.value :=
  eval_centered _ (fun i _ => a.coeff_centered i)

theorem coeff_pack {C : Nat → Mat (m+1)} {k : Nat} (hk : k ≤ L) (hc : Centered (C k)) :
    (pack L C).coeff k = C k := by
  rw [coeff_in _ hk]; exact recover hc

theorem pack_coeff (a : Table L m) : pack L a.coeff = a := by
  funext i
  rw [pack, coeff_in _ (Nat.le_of_lt_succ i.isLt)]
  exact encode_decode _

theorem freeze_zero (a : Table L m) (y : Data m) : (a.freeze y).coeff 0 = decode y := by
  rw [coeff_in _ (Nat.zero_le _)]; rfl

theorem freeze_pos (a : Table L m) (y : Data m) (k : Nat) (hk : 0 < k) :
    (a.freeze y).coeff k = a.coeff k := by
  simp only [coeff, freeze, ite_eq_right (Nat.ne_of_gt hk)]

theorem freeze_lift (R : Rep (m+1) V) (a : Table L m) (s : Mat (m+1)) (y : Data m) :
    Box.lift (L := L) R (a.freeze y).coeff (add s (a.defect y)) =
    fun u => addV (Box.lift R a.coeff s u) (Box.diag (R.op (a.defect y)) u) := by
  apply lift_defect
  · rw [freeze_zero, defect, rebase]
  · exact fun k hk _ => freeze_pos a y k hk

theorem tail_identity (R : Rep (m+1) V) (a : Table L m) (s : Mat (m+1)) (u : V) :
    (4 : Rat)^L * (q (R.op s) u - q (R.op a.value) u) =
    ip (Box.star u) (Box.lift R a.coeff s (Box.single (L := L) 0 u)) := by
  rw [value, R.op_eval]
  exact (Box.tests R a.coeff s L s).tail_identity u

end Table

/-- Simultaneous induction invariant for the *same* stored center and the
    independent exact endpoint. Constructed by the row rules below. -/
structure Aligned (R : Rep (m+1) V) (D e : Rat) (j : Nat) (X : Mat (m+1))
    (a : Table L m) (s : Mat (m+1)) : Prop where
  series : Chain .series D e j (Box.diag (L := L) (R.op X)) (Box.lift R a.coeff s)
  center : Chain .center D e j (R.op X) (R.op (a.coeff 0))

namespace Aligned

theorem of_pack {C : Nat → Mat (m+1)} (hc : ∀ i, i ≤ L → Centered (C i))
    (hs : Chain .series D e j (Box.diag (L := L) (R.op X)) (Box.lift R C s))
    (hz : Chain .center D e j (R.op X) (R.op (C 0))) :
    Aligned R D e j X (Table.pack L C) s := by
  have h := fun k hk => Table.coeff_pack (C := C) hk (hc k hk)
  constructor
  · rw [lift_trunc R h]; exact hs
  · rw [h 0 (Nat.zero_le _)]; exact hz

theorem freeze (h : Aligned R D e j X a s) {y : Data m}
    (hl : Lower (1/D) (R.op X)) (hr : Near e (R.op (decode y)) (R.op (a.coeff 0))) :
    Aligned R D e (j+1) X (a.freeze y) (add s (a.defect y)) := by
  constructor
  · have he := hr
    rw [← a.freeze_zero y] at he
    simpa only [Table.freeze_zero, Table.defect] using
      freeze_series R h.series hl he (fun k hk _ => a.freeze_pos y k hk)
  · rw [Table.freeze_zero]; exact h.center.at_center hl hr

theorem pad (h : Aligned R D e j X a s) (hl : Lower (1/D) (R.op X)) (he : 0 ≤ e)
    (hj : j ≤ b) : Aligned R D e b X a s :=
  ⟨h.series.pad ((Box.layout L V).lower (Box.diagonal _) hl) he hj, h.center.pad hl he hj⟩

theorem estimate (h : Aligned R D e j X a s) (hD : 0 < D) (he : 0 ≤ e)
    (hb : 2*(j : Rat)*D*e ≤ 1/6) (hl : Lower (1/D) (R.op X)) (hu : Upper D (R.op X)) :
    Estimate L j D e (R.op X) (R.op s) (fun k => R.op (a.coeff k)) :=
  Ball.estimate hD he hb hl hu ((Box.layout L V).sa (Box.diagonal _) (R.op_sa _))
    h.series h.center (Box.tests R a.coeff s L X)

theorem bound (h : Aligned R D e j X a s) (hD : 0 < D) (he : 0 ≤ e)
    (hb : 2*(j : Rat)*D*e ≤ 1/6) (hl : Lower (1/D) (R.op X)) (hu : Upper D (R.op X))
    {k : Nat} (hk : k ≤ L) : Err (3*D*2^k) (R.op (a.coeff k)) :=
  (Box.tests R a.coeff s L X).coeff_all (h.series.sound hD he hb)
    ((Box.layout L V).sa (Box.diagonal _) (R.op_sa _)) (rate_bounds .series hD he hb).1
    (hl.psd (Rat.le_of_lt (reciprocal_pos hD))) hu hk

theorem coords (h : Aligned R D e j X a s) (hD : 0 < D) (he : 0 ≤ e)
    (hb : 2*(j : Rat)*D*e ≤ 1/6) (hl : Lower (1/D) (R.op X)) (hu : Upper D (R.op X))
    (hn : 2 ≤ m+1) (k : Fin (L+1)) (i : Fin m) :
    let W : Rat := 3*D*2^k.val
    (-W ≤ (a k).1 ∧ (a k).1 ≤ W) ∧ (-W ≤ (a k).2 i ∧ (a k).2 i ≤ W) := by
  have hk := Nat.le_of_lt_succ k.isLt
  have hc := R.coordinate_bound hn (a.coeff_centered k.val) (h.bound hD he hb hl hu hk) i.castSucc
  rw [Table.coeff_in _ hk] at hc
  let z := encode (decode (a k))
  change (-_ ≤ z.1 ∧ z.1 ≤ _) ∧ (-_ ≤ z.2 i ∧ z.2 i ≤ _) at hc
  unfold z at hc
  simpa only [encode_decode] using hc

end Aligned

#print axioms Table.pack_coeff
#print axioms Table.freeze_lift
#print axioms Table.tail_identity
#print axioms Aligned.freeze
#print axioms Aligned.estimate
#print axioms Aligned.coords

end CCV.Slots
