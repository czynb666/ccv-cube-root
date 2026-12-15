import CCV.InverseCursor.Base
import CCV.OutCursor.Primitives

namespace CCV.InverseCursor
open BuildCursor MixedCursor
open MixedClear (Port)
open MixedCoefficients
open Sharing (Build parB pureB)

set_option autoImplicit false

namespace Dot

variable {z i : Nat}

def factor (B n : E) : Plan Fraction :=
  chain (OutCursor.number (B+2) n) fun num =>
  chain (OutCursor.number (B+2) (n-1)) fun den => skip ⟨num,den⟩

theorem factor_models (B n : E) : Models z i (FractionOK z i) (factor B n)
    (Ports.factorB (val z i B) (val z i n)) := by
  unfold factor Ports.factorB Ports.pairB
  exact (OutCursor.number_models (B+2) n).chain fun _ _ hn =>
    (OutCursor.number_models (B+2) (n-1)).chain fun _ _ hd => skip_models ⟨hn,hd⟩

/-- The whole table is observable, even where no gates are allocated. -/
private def padded (n N : E) (u : Fraction) (f : E → Plan Fraction) : Plan (E → Fraction) :=
  tabulate n N fun t b =>
    let c := f t b
    ⟨.iteLt t n c.size 0, ⟨switch t n c.out.num u.num, switch t n c.out.den u.den⟩, c.emit⟩

private theorem padded_models {n N : E} {S : Nat} {u U} {f : E → Plan Fraction}
    {F : Fin (val z i n) → Build Port} (hN : val z i N = S) (hu : FractionOK z i u U)
    (hf : ∀ (t : E) (j : Fin (val z i n)), val z i t = j.val →
      Models z i (FractionOK z i) (f t) (F j)) (hs : ∀ j b, (F j b).size = S) :
    Models z i (Table z i (FractionOK z i)) (padded n N u f) (parB (val z i n) S fun t =>
      if ht : t < val z i n then F ⟨t,ht⟩ else pureB U) := by
  subst S
  apply tabulate_models
  · intro t b
    by_cases ht : val z i t < val z i n
    · rw [dite_eq_left ht]
      have hc := hf t ⟨_,ht⟩ rfl b
      refine ⟨?_, ⟨?_,?_⟩, hc.gate⟩
      · exact (ite_eq_left ht).trans hc.size
      · simpa only [ite_eq_left ht] using switch_ok t n hc.out.num hu.num
      · simpa only [ite_eq_left ht] using switch_ok t n hc.out.den hu.den
    · rw [dite_eq_right ht]
      have pad (x : Wire) {y Y} (hy : BusOK z i y Y) : BusOK z i (switch t n x y) Y := by
        simpa only [ite_eq_right ht] using
          switch_ok t n (show BusOK z i x (wireVal z i x) from fun _ => rfl) hy
      exact ⟨ite_eq_right ht, ⟨pad _ hu.num,pad _ hu.den⟩,
        fun _ _ _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  · intro t ht b
    rw [dite_eq_left ht]
    exact hs _ b

def lanes (n N : E) (f : E → Plan Fraction) : Plan (E → Fraction) :=
  chain (padded n N ⟨0,0⟩ f) skip

theorem lanes_models (n N : E) {f : E → Plan Fraction} {F : Fin (val z i n) → Build Port}
    (hf : ∀ (t : E) (j : Fin (val z i n)), val z i t = j.val →
      Models z i (FractionOK z i) (f t) (F j)) (hs : ∀ j b, (F j b).size = val z i N) :
    Models z i (LanesOK z i) (lanes n N f) (MixedKernel.lanesB (val z i n) (val z i N) F) := by
  have hu : FractionOK z i ⟨0,0⟩ ⟨fun _ => 0,fun _ => 0⟩ := ⟨fun _ => rfl,fun _ => rfl⟩
  unfold lanes MixedKernel.lanesB
  refine (padded_models (N := N) rfl hu hf hs).chain fun a A ha => skip_models ?_
  intro t j ht
  change FractionOK z i (a t) (A j.val)
  rw [← ht]
  exact ha t

variable (f : Fractions)

def products (B n : E) (u : Fraction) (x y : E → Fraction) : Plan (E → Fraction) :=
  padded n (MixedRoots.Coeff.mul (.ofExpr B)).term u fun t => f.mul B (x t) (y t)

theorem products_models (B n : E) {u U x y} {X Y : Fin (val z i n) → Port}
    (hu : FractionOK z i u U) (hx : LanesOK z i x X) (hy : LanesOK z i y Y) :
    Models z i (Table z i (FractionOK z i)) (products f B n u x y)
      (Ports.lanesB (val z i B) U X Y) := by
  unfold products Ports.lanesB
  exact padded_models (F := fun j => Ports.mulB (val z i B) (X j) (Y j))
    ((MixedRoots.Coeff.mul (.ofExpr B)).spec z (IndexExpr.arg i)) hu
    (fun t j ht => f.mul_models B (hx t j ht) (hy t j ht)) (fun _ _ => Ports.mul_size ..)

def dot (B n : E) (u : Fraction) (x y : E → Fraction) : Plan Fraction :=
  chain (factor B n) fun a =>
  chain (products f B n u x y) fun v =>
  chain (f.sum B n u v) (f.mul B a)

theorem dot_models (B n : E) {u U x y} {X Y : Fin (val z i n) → Port}
    (hu : FractionOK z i u U) (hx : LanesOK z i x X) (hy : LanesOK z i y Y) :
    Models z i (FractionOK z i) (dot f B n u x y) (Ports.dotB (val z i B) U X Y) := by
  unfold dot Ports.dotB
  exact (factor_models B n).chain fun _ _ ha =>
    (products_models f B n hu hx hy).chain fun _ _ hv =>
    (f.sum_models B n hu hv).chain fun _ _ hs => f.mul_models B ha hs

def fdot (B n : E) (u : Fraction) (x y : Mat) := dot f B n u x.z y.z

theorem fdot_models (B n : E) {u U x y} {X Y : Ports.Matrix (val z i n)}
    (hu : FractionOK z i u U) (hx : MatOK z i x X) (hy : MatOK z i y Y) :
    Models z i (FractionOK z i) (fdot f B n u x y) (MixedKernel.fdotB (val z i B) U X Y) :=
  dot_models f B n hu hx.z hy.z

end Dot

def dots (f : MixedCursor.Fractions) : Dots where
  lanes := Dot.lanes
  fdot := Dot.fdot f
  lanes_models := Dot.lanes_models
  fdot_models := Dot.fdot_models f

#print axioms Dot.factor_models
#print axioms Dot.products_models
#print axioms Dot.dot_models
#print axioms Dot.fdot_models
#print axioms Dot.lanes_models
#print axioms dots

end CCV.InverseCursor
