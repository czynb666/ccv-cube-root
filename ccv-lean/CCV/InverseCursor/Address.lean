import CCV.InverseCursor.Stage
import CCV.BuildCursor.Tree

namespace CCV.InverseCursor
open BuildCursor MixedCursor IndexExpr
open MixedCoefficients

set_option autoImplicit false

variable {z i : Nat}

def pick (a b : E) (x y : Fraction) : Fraction :=
  ⟨switch a b x.num y.num, switch a b x.den y.den⟩

/-- Only the selected branch needs a valid coordinate. -/
theorem pick_ok (a b : E) {x y X}
    (hl : val z i a < val z i b → FractionOK z i x X)
    (hr : ¬val z i a < val z i b → FractionOK z i y X) :
    FractionOK z i (pick a b x y) X := by
  have sel {u v : Wire} {U : Sharing.Bus}
      (hu : val z i a < val z i b → BusOK z i u U)
      (hv : ¬val z i a < val z i b → BusOK z i v U) : BusOK z i (switch a b u v) U := by
    intro t
    change (if wireVal z i a.wk t < wireVal z i b.wk t then wireVal z i u t else wireVal z i v t) = _
    rw [wk, wk]
    split
    · exact hu ‹_› t
    · exact hv ‹_› t
  exact ⟨sel (fun h => (hl h).num) (fun h => (hr h).num),
    sel (fun h => (hl h).den) (fun h => (hr h).den)⟩

def coord (k c : E) (u : Fraction) (x : Mat) : Fraction :=
  pick c 1 x.a (pick (c-1) k (x.z (c-1)) u)

theorem coord_ok (k c : E) {u U x} {X : Ports.Matrix (val z i k+1)}
    (hu : FractionOK z i u U) (hx : MatOK z i x X) :
    FractionOK z i (coord k c u x) (Ports.coord U X (val z i c)) := by
  refine pick_ok c 1 ?_ fun h => ?_
  · intro h
    rw [Nat.lt_one_iff.mp h]
    exact hx.a
  have hc : val z i c = val z i (c-1) + 1 := (Nat.sub_add_cancel (Nat.le_of_not_lt h)).symm
  rw [hc, Ports.coord]
  refine pick_ok (c-1) k ?_ ?_
  · intro ht
    rw [dite_eq_left ht]
    exact hx.z (c-1) _ rfl
  · intro ht
    rw [dite_eq_right ht]
    exact hu

def capacity (P : E) : E := (MixedRoots.Shape.pad (.ofExpr P)).term

theorem val_capacity (z i : Nat) (P : E) : val z i (capacity P) = MixedSchedule.pad (val z i P) :=
  (MixedRoots.Shape.pad (.ofExpr P)).spec z (arg i)

def parent (P k : E) (q : Column) : E :=
  let r := match q with | .A r | .Q r _ => r
  r % (P*(k+1)) / (k+1)

theorem val_parent (z i : Nat) (P k : E) (q : Column) :
    val z i (parent P k q) = (q.eval z i).parent (val z i P) (val z i k) := by cases q <;> rfl

private def start (P k t j : E) : E := t * (P*(k+1)) + j*(k+1)

private def inside (x r n : E) : E := .iteLt r x 0 (.iteLt r (x+n) 1 0)

private theorem inside_iff (z i : Nat) (x r n : E) :
    0 < val z i (inside x r n) ↔ val z i x ≤ val z i r ∧ val z i r < val z i x + val z i n := by
  change 0 < (if val z i r < val z i x then 0 else
    if val z i r < val z i x + val z i n then 1 else 0) ↔ _
  split
  · omega
  · split <;> omega

private def pairTest (e t x r y l n : E) : E :=
  .iteLt e t (.iteLt 0 (inside x r n) (inside y l n) 0) 0

private theorem pairTest_iff (z i : Nat) (e t x r y l n : E) :
    0 < val z i (pairTest e t x r y l n) ↔ val z i e < val z i t ∧
      (val z i x ≤ val z i r ∧ val z i r < val z i x + val z i n) ∧
      (val z i y ≤ val z i l ∧ val z i l < val z i y + val z i n) := by
  rw [← inside_iff, ← inside_iff]
  change 0 < (if val z i e < val z i t then
    if 0 < val z i (inside x r n) then val z i (inside y l n) else 0 else 0) ↔ _
  split
  · split <;> omega
  · omega

private theorem guarded_ok {test : E} {p : Prop} [Decidable p] {x y X Y}
    (hp : 0 < val z i test ↔ p) (hx : FractionOK z i x X) (hy : FractionOK z i y Y) :
    FractionOK z i (pick 0 test x y) (if p then X else Y) := by
  apply pick_ok
  · intro h
    rw [ite_eq_left (hp.mp h)]
    exact hx
  · intro h
    rw [ite_eq_right (mt hp.mpr h)]
    exact hy

/-- Static aliases: the second Q index fixes the order, and is never exchanged with the first. -/
def port (P k t j c : E) (q : Column) (o : Outputs) : Fraction :=
  let a := parent P k q
  match q with
  | .A r =>
    let x := start P k t a
    pick 0 (inside x r (k+1)) (coord k c o.zero (o.A (r-x))) o.zero
  | .Q r l =>
    let e := l / (P*(k+1))
    let x := start P k (t-e-1) a
    let y := start P k e j
    pick 0 (pairTest e t x r y l (k+1)) (coord k c o.zero (o.Q (r-x) (l-y))) o.zero

theorem port_ok (P k t j c : E) (q : Column) {o} {O : MixedKernel.Table (val z i k)}
    (ho : OutputsOK z i o O) : FractionOK z i (port P k t j c q o)
      ((q.eval z i).port (val z i P) (val z i t) (val z i j) (val z i c) O) := by
  cases q with
  | A r =>
    let x := start P k t (parent P k (.A r))
    exact guarded_ok (inside_iff z i x r (k+1)) (coord_ok k c ho.zero (ho.A (r-x))) ho.zero
  | Q r l =>
    let e := l / (P*(k+1))
    let x := start P k (t-e-1) (parent P k (.Q r l))
    let y := start P k e j
    exact guarded_ok (pairTest_iff z i e t x r y l (k+1))
      (coord_ok k c ho.zero (ho.Q (r-x) (l-y))) ho.zero

#print axioms coord_ok
#print axioms val_parent
#print axioms port_ok

end CCV.InverseCursor
