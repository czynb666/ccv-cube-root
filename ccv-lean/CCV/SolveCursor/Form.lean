import CCV.SolveCursor.Base

namespace CCV.SolveCursor
open BuildCursor StageCursor MixedCursor MixedDag IndexExpr

variable (a : StageCursor.Alu) {z i : Nat}

/-- Reversing the first test keeps exactly the original orientation on a tie. -/
def coeff (W m : E) (p : Sys Wire) (x : Wire) (r j k : E) : Plan Wire :=
  a.add (Level.ceil (.ofExpr W)).pow W
    (EngineCursor.pickLt (lev m j) (lev m k) x (p.Q r j k))
    (EngineCursor.pickLt (lev m k) (lev m j) (p.Q r k j) x)

theorem coeff_models (W m r j k : E) {p P x X} (hp : IntsOK z i p P) (hx : BusOK z i x X) :
    Models z i (BusOK z i) (coeff a W m p x r j k)
      (coeffB (val z i W) (val z i m) P X (val z i r) (val z i j) (val z i k)) := by
  simp only [coeffB, ← Nat.not_lt, ite_not]
  exact a.add_models W ((Level.ceil (.ofExpr W)).spec z (arg i))
    (EngineCursor.pickLt_ok (lev m j) (lev m k) hx (hp.Q r j k))
    (EngineCursor.pickLt_ok (lev m k) (lev m j) (hp.Q r k j) hx)

def formCell (W m n : E) (p : Sys Wire) (x : Wire) (u : Cols) (r j : E) : Plan Wire :=
  chain (tabulate n (addSize W) (coeff a W m p x r j)) fun c =>
  chain (a.zdot W n c u) fun t =>
  a.add (Level.ceil (.ofExpr W)).pow W (p.A r j) t

theorem formCell_models (W m n r j : E) {p P x X u U}
    (hp : IntsOK z i p P) (hx : BusOK z i x X) (hu : ColsOK z i u U) :
    Models z i (BusOK z i) (formCell a W m n p x u r j)
      (formCellB (val z i W) (val z i m) (val z i n) P X U (val z i r) (val z i j)) := by
  unfold formCell formCellB
  rw [← val_addSize z i W]
  refine Models.chain (R := ColsOK z i) ?_ ?_
  · refine tabulate_models (fun k => coeff_models a W m r j k hp hx) ?_
    intro k _ b
    rw [coeffB, Sharing.addB_size, val_addSize]
  · intro c C hc
    refine (a.zdot_models W n hc hu).chain fun _ _ ht => ?_
    exact a.add_models W ((Level.ceil (.ofExpr W)).spec z (arg i)) (hp.A r j) ht

def form (W m n : E) (p : Sys Wire) (x : Wire) (u : Cols) : Plan Grid :=
  tabulate n (n * cellSize W n) fun r =>
  tabulate n (cellSize W n) (formCell a W m n p x u r)

theorem form_models (W m n : E) {p P x X u U}
    (hp : IntsOK z i p P) (hx : BusOK z i x X) (hu : ColsOK z i u U) :
    Models z i (GridOK z i) (form a W m n p x u)
      (formB (val z i W) (val z i m) (val z i n) P X U) := by
  unfold form formB
  rw [← val_cellSize z i W n]
  refine tabulate_models (fun r => ?_) (fun _ _ _ => rfl)
  refine tabulate_models (fun j => formCell_models a W m n r j hp hx hu) ?_
  intro j _ b
  simp only [formCellB, Sharing.seqB, Sharing.parB, SeriesDag.zdotB, Sharing.sDotWordB_size,
    Sharing.addB_size, val_cellSize, formCellN, SeriesDag.zdotN]

#print axioms coeff_models
#print axioms formCell_models
#print axioms form_models

end CCV.SolveCursor
