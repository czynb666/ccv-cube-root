import CCV.OutCursor.Layout
import CCV.OutCursor.Primitives
import CCV.StageCursor.Operators

namespace CCV.OutCursor
open BuildCursor StageCursor Layout
open Sharing (Build Bus parB pureB seqB signWire)

variable {z i : Nat}

/-- The sum builder can read the output of a row past `n`; these rows
    allocate nothing and have the all-zero address function. -/
def group (n s : E) (a : E → Plan Wire) : Plan Cols :=
  tabulate n s fun j => branch j n (a j) (skip 0)

theorem group_models {n s : E} {a : E → Plan Wire} {S : Nat}
    {p : Fin (val z i n) → Build Bus} (hs : val z i s = S)
    (ha : ∀ j (hj : val z i j < val z i n), Models z i (BusOK z i) (a j) (p ⟨val z i j,hj⟩))
    (hp : ∀ j b, (p j b).size = S) :
    Models z i (ColsOK z i) (group n s a) (parB (val z i n) S fun j =>
      if hj : j < val z i n then p ⟨j,hj⟩ else pureB (fun _ => 0)) := by
  subst S
  apply tabulate_models
  · intro j
    apply branch_models
    · intro hj
      rw [dite_eq_left hj]
      exact ha j hj
    · intro hj
      rw [dite_eq_right (Nat.not_lt.mpr hj)]
      exact skip_models (fun _ => rfl)
  · intro j hj b
    rw [dite_eq_left hj]
    exact hp _ b

def accumulate (P n : E) (k : Nat) (f : Cols) : Plan Wire :=
  let t := IndexExpr.Rows.rounds n
  let w := work P n k
  extend (w+t) (signedSum (cap P n) (cover n) t w n f)

theorem accumulate_models (P n : E) (k : Nat) {f F} (hf : ColsOK z i f F) :
    let W := MixedSchedule.Readout.work (val z i P) (val z i n) k
    let t := Series.rounds (val z i n)
    let H := MixedSchedule.Readout.height (val z i P) (val z i n)
    Models z i (BusOK z i) (accumulate P n k f)
      (seqB (Sharing.sSumWideB H t W (val z i n) F) fun x => pureB (signWire (W+t) 0 x)) := by
  dsimp only
  let t := IndexExpr.Rows.rounds n
  have ht : val z i t = Series.rounds (val z i n) := IndexExpr.Rows.eval_rounds n z (IndexExpr.arg i)
  rw [← work_eq z i P n k]
  exact extend_models (w := work P n k + t) (congrArg (val z i (work P n k) + ·) ht)
    (signedSum_models t (work P n k) n (cap_eq z i P n) (cover_eq z i n) ht hf)

def widened (op : Binary Wire) (P n : E) (k : Nat) (x y : Wire) : Plan Wire :=
  op (cap P n) (work P n (k+1)) (signPad (work P n k) 0 x) (signPad (work P n k) 0 y)

theorem widened_models {op p} (hop : BinSpec BusOK op p) (P n : E) (k : Nat)
    {x X y Y} (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    let W := MixedSchedule.Readout.work (val z i P) (val z i n) k
    let U := MixedSchedule.Readout.work (val z i P) (val z i n) (k+1)
    let H := MixedSchedule.Readout.height (val z i P) (val z i n)
    Models z i (BusOK z i) (widened op P n k x y) (p H U (signWire W 0 X) (signWire W 0 Y)) := by
  dsimp only
  rw [← work_eq z i P n k, ← work_eq z i P n (k+1)]
  exact hop (work P n (k+1)) (cap_eq z i P n) (signPad_ok _ 0 hx) (signPad_ok _ 0 hy)

theorem product_models (P n : E) (k : Nat) {x X y Y} (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (signedMul (cap P n) (work P n k) x y)
      (Sharing.sMulWordB (MixedSchedule.Readout.height (val z i P) (val z i n))
        (MixedSchedule.Readout.work (val z i P) (val z i n) k) X Y) := by
  rw [← work_eq z i P n k]
  exact signedMul_models _ (cap_eq z i P n) hx hy

#print axioms group_models
#print axioms accumulate_models
#print axioms widened_models
#print axioms product_models
end CCV.OutCursor
