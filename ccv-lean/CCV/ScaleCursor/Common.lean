import CCV.ScaleCursor.Shape

namespace CCV.ScaleCursor
open BuildCursor StageCursor MixedCursor

-- A local name for the private builder in MixedClear.commonB, checked by defeq.
private def groupB (n b : Nat) (P : MixedSeries.System MixedClear.Port) (r j : Nat) :
    Sharing.Build Sharing.Bus :=
  let tree := MixedClear.prodB (MixedClear.width n b) (Series.rounds (n+1)) (b+2)
  if j < n then tree (n+1) (fun k => if k < n then (P.Q r j k).den else (P.A r j).den)
  else tree 1 (fun _ => (P.u r).den)

private theorem group_size (n b : Nat) (P : MixedSeries.System MixedClear.Port) (r j s : Nat) :
    (groupB n b P r j s).size = MixedClear.prodN (MixedClear.width n b) (Series.rounds (n+1)) := by
  dsimp only [groupB]
  split <;> exact MixedClear.prod_size ..

variable (R : Arithmetic) {z i : Nat}

/-- The source group keeps the same tree span but has only one active leaf. -/
private def group (n b : E) (p : Sys Fraction) (r j : E) : Plan Wire :=
  R.product (widthE n b) (cover (n+1)) (b+2) (.iteLt j n (n+1) 1) fun k =>
    selectBus j n (selectBus k n (p.Q r j k).den (p.A r j).den) (p.u r).den

private theorem group_models (n b r j : E) {p P} (hp : PortsOK z i p P) :
    Models z i (BusOK z i) (group R n b p r j)
      (groupB (val z i n) (val z i b) P (val z i r) (val z i j)) := by
  have h := R.product_models (widthE n b) (b+2) (.iteLt j n (n+1) 1)
    (F := fun k => if val z i j < val z i n then
      (if k < val z i n then (P.Q (val z i r) (val z i j) k).den else (P.A (val z i r) (val z i j)).den)
      else (P.u (val z i r)).den)
    (cover_eq z i (n+1)) (fun k => selectBus_ok j n
      (selectBus_ok k n (hp.Q r j k).den (hp.A r j).den) (hp.u r).den)
  have count : val z i (.iteLt j n (n+1) 1) =
      (if val z i j < val z i n then val z i n + 1 else 1) := rfl
  rw [count, val_widthE] at h
  by_cases hj : val z i j < val z i n
  · simp only [groupB, ite_eq_left hj] at h ⊢
    exact h
  · simp only [groupB, ite_eq_right hj] at h ⊢
    exact h

def common (n b : E) (p : Sys Fraction) : Plan Wire :=
  let W := widthE n b
  let span := cover (n+1)
  let C := prodNE W (n+1)
  let row := fun r => chain (tabulate (n+1) C (group R n b p r)) (R.product W span W (n+1))
  chain (tabulate n ((n+1)*C+C) row) (R.product W span W n)

theorem common_models (n b : E) {p P} (hp : PortsOK z i p P) :
    Models z i (BusOK z i) (common R n b p)
      (MixedClear.commonB (val z i n) (val z i b) P) := by
  let W := widthE n b
  let C := prodNE W (n+1)
  have hc : val z i C = MixedClear.prodN (val z i W) (Series.rounds (val z i n+1)) :=
    val_prodNE z i W (n+1)
  dsimp only [common, MixedClear.commonB]
  rw [← val_widthE z i n b, ← hc]
  refine Models.chain (R := ColsOK z i) ?_ fun _ _ hf =>
    R.product_models W W n (cover_eq z i (n+1)) hf
  refine tabulate_models (k := n) (n := (n+1)*C+C) ?_ ?_
  · intro r
    refine Models.chain (R := ColsOK z i) ?_ fun _ _ hf =>
      R.product_models W W (n+1) (cover_eq z i (n+1)) hf
    refine tabulate_models (k := n+1) (n := C)
      (p := groupB (val z i n) (val z i b) P (val z i r))
      (fun j => group_models R n b r j hp) ?_
    intro j _ s
    rw [group_size, ← val_widthE z i n b]
    exact hc.symm
  · intro r _ s
    simp only [Sharing.seqB, Sharing.parB, MixedClear.prod_size]
    exact congrArg ((val z i n+1)*val z i C + ·) hc.symm

#print axioms common_models

end CCV.ScaleCursor
