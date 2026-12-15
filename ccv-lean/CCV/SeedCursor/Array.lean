import CCV.SeedCursor.Back
import CCV.SeedCursor.Field
import CCV.SeedCursor.Layout

namespace CCV.SeedCursor
open BuildCursor IndexExpr MixedSchedule

variable {z i : Nat} (A : MixedCursor.Arithmetic) (m P k : E)

def word (t : E) (d : Bool) : E → RowCursor.Term 1 :=
  field d m P (k+1) (Layout.row P k t) (Layout.column P k t) (Layout.short P k)

theorem eval_word (t j : E) (d : Bool) (hn : 3 ≤ val z i k+1) :
    let q := MixedBoot.part (val z i P) (val z i k) (val z i t)
    Encoding.Circuit.clip (val z i (Layout.cut m P k)) ((word m P k t d j).eval z (arg i)) =
      (if d then Boot.denominator hn (val z i m) q.1 q.2
        else MixedBoot.num hn (val z i m) q.1 q.2) (val z i j) := by
  intro q
  obtain ⟨hr,hc⟩ := Layout.part_eq P k z i t
  rw [Layout.cut_eq]
  refine (eval_field d m P (k+1) (Layout.row P k t) (Layout.column P k t)
    (Layout.short P k) j z (arg i) hn q.1 q.2 rfl hr hc).trans ?_
  change Boot.field hn (val z i m) q.1 (test d (val z i (Layout.short P k)) (val z i j) q.2) = _
  rw [Layout.short_eq P k z i]
  cases d <;> rfl

def coord (t : E) : Plan Wire :=
  lane A (Layout.short P k) (Layout.wide P k) (Layout.scaleBit P k) (Layout.cells m P k)
    (Layout.cut m P k) (word m P k t false) (word m P k t true)

theorem coord_models (hn : 3 ≤ val z i k+1) (t : E) :
    Models z i (BusOK z i) (coord A m P k t)
      (MixedBoot.coordB hn (val z i m) (val z i P) id (val z i t)) := by
  unfold coord MixedBoot.coordB
  rw [← Layout.short_eq P k z i, ← Layout.wide_eq P k z i, ← Layout.scaleBit_eq P k z i]
  exact lane_models A _ _ _ _ _ _ _ _ _ (Layout.cells_eq m P k z i)
    (fun j => eval_word m P k t j false hn) (fun j => eval_word m P k t j true hn)

/-- A single lane determines the common pitch, independently of the selected row. -/
def pitch : E := (coord A m P k 0 0).size

theorem pitch_eq (hn : 3 ≤ val z i k+1) :
    val z i (pitch A m P k) = MixedBoot.stride (val z i m) (val z i P) (val z i k+1) :=
  (coord_models A m P k hn 0 0).size.trans (MixedBoot.coord_size hn _ _ _ _ _)

def array : Plan (E → Wire) := tabulate (Layout.count P k) (pitch A m P k) (coord A m P k)

theorem array_models (hn : 3 ≤ val z i k+1) :
    Models z i (Table z i (BusOK z i)) (array A m P k)
      (MixedBoot.arrayB hn (val z i m) (val z i P) id) := by
  unfold array MixedBoot.arrayB
  rw [← Layout.count_eq P k z i, ← pitch_eq A m P k hn]
  exact tabulate_models (coord_models A m P k hn) fun t _ b =>
    (MixedBoot.coord_size hn _ _ _ t b).trans (pitch_eq A m P k hn).symm

#print axioms eval_word
#print axioms coord_models
#print axioms array_models

end CCV.SeedCursor
