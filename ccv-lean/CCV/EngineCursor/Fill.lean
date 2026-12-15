import CCV.EngineCursor.Scan
import CCV.EngineCursor.Dimensions
import CCV.EngineCursor.Dot

namespace CCV.EngineCursor
open BuildCursor StageCursor Sharing SeriesDag Series

private theorem rhs_size (B m n : Nat) (P : Pins) (C : Matrix) (b : Nat) :
    (Table.rhsB B m n P C b).size = Table.rhsN (width B m) B m := by
  simp only [Table.rhsB, Table.rhsN, seqB, zlitB, parB, Nat.mul_one]

theorem column_layout (B m : Nat) (P : Pins) (S : Matrix) :
    Layout (Table.fillB B m P S) (fun t => Table.stepB B m t P S) (Table.stepN B m) := by
  constructor
  · intro t; rw [Table.fillB]
  · intro t x b
    simp only [Table.stepB, seqB, parB, pureB, rhs_size, Nat.add_zero, Table.stepN]

/-- A write takes the same addresses for any previous table. All other
    columns remain aliases of that previous table, even beyond its extent. -/
theorem column_out (B m n : Nat) (P : Pins) (S C X : Matrix) (b j k : Nat) :
    (Table.stepB B m n P S C b).out j k =
      if k = n+1 then (Table.stepB B m n P S X b).out j k else C j k := by
  by_cases hk : k = n+1
  · simp only [Table.stepB, seqB, parB, pureB, rhs_size, ite_eq_left hk]
    rw [dot_out _ _ _ (S j) (Table.rhsB B m n P C b).out (S j) (Table.rhsB B m n P X b).out]
  · simp only [Table.stepB, seqB, pureB, ite_eq_right hk]

theorem filled_at (B m : Nat) (P : Pins) (S : Matrix) (b t j k : Nat) :
    (Table.fillB B m P S t b).out j k =
      let c := Table.fillB B m P S 0 b
      if k < 1 then c.out j k else if t < k then c.out j k else
        (Table.stepB B m (k-1) P S c.out (b + c.size + (k-1)*Table.stepN B m)).out j k := by
  dsimp only
  induction t with
  | zero =>
    by_cases hk : k < 1
    · rw [ite_eq_left hk]
    · rw [ite_eq_right hk, ite_eq_left (by omega)]
  | succ t ih =>
    rw [(column_layout B m P S).succ]
    simp only [seqB, (column_layout B m P S).size t, ← Nat.add_assoc]
    rw [column_out B m t P S _ (Table.fillB B m P S 0 b).out]
    by_cases hk : k = t+1
    · subst k
      rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]
    · rw [ite_eq_right hk, ih]
      simp only [show t+1 < k ↔ t < k by omega]

variable (l : Literals) (r : RowOps) (B m : E) {z i : Nat} {p : Masks} {P : Pins}
  {s : Grid} {S : Matrix}

def first (l : Literals) (B m : E) : Plan Grid :=
  chain (l.one (w B m)) fun x => skip (fun _ _ => x)

theorem first_models (P : Pins) (S : Matrix) :
    Models z i (GridOK z i) (first l B m) (Table.fillB (val z i B) (val z i m) P S 0) := by
  rw [Table.fillB, ← val_w z i B m]
  exact (l.one_models (w B m)).chain fun _ _ hx => skip_models (fun _ _ => hx)

def columnView (p : Masks) (s : Grid) (b t : E) : Grid := fun j k =>
  let c := first l B m b
  let addr := b + c.size + (k-1)*columnD B m
  let old := c.out j k
  pickLt k 1 old (pickLt t k old ((r.step B m (k-1) p s c.out addr).out j k))

theorem columnView_ok (hp : MasksOK z i p P) (hs : GridOK z i s S) (b t : E) :
    GridOK z i (columnView l r B m p s b t)
      (Table.fillB (val z i B) (val z i m) P S (val z i t) (val z i b)).out := by
  intro j k
  have h := first_models (z := z) (i := i) l B m P S b
  let addr := b + (first l B m b).size + (k-1)*columnD B m
  have ha : val z i addr = val z i b +
      (Table.fillB (val z i B) (val z i m) P S 0 (val z i b)).size +
      (val z i k - 1)*Table.stepN (val z i B) (val z i m) := by
    rw [← h.size, ← val_columnD]
    rfl
  have e := (r.step_models B m (k-1) hp hs h.out addr).out j k
  rw [ha] at e
  rw [filled_at]
  exact pickLt_ok k 1 (h.out j k) (pickLt_ok t k (h.out j k) e)

def fill (p : Masks) (s : Grid) (n : E) : Plan Grid :=
  scan n (columnD B m) (first l B m) (columnView l r B m p s) (fun t => r.step B m t p s)

theorem fill_models (hp : MasksOK z i p P) (hs : GridOK z i s S) (n : E) :
    Models z i (GridOK z i) (fill l r B m p s n)
      (Table.fillB (val z i B) (val z i m) P S (val z i n)) := by
  have h := column_layout (val z i B) (val z i m) P S
  rw [← val_columnD z i B m] at h
  unfold fill
  exact scan_models h (first_models l B m P S) (columnView_ok l r B m hp hs)
    (fun t _ _ _ hc => r.step_models B m t hp hs hc)

theorem table_models (hp : MasksOK z i p P) (hs : GridOK z i s S) :
    Models z i (GridOK z i) (fill l r B m p s B) (tableB (val z i B) (val z i m) P S) :=
  fill_models l r B m hp hs B

#print axioms column_out
#print axioms filled_at
#print axioms columnView_ok
#print axioms fill_models
#print axioms table_models

end CCV.EngineCursor
