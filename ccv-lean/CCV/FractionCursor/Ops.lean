import CCV.MixedCursor.Parts
import CCV.BuildCursor.Series

namespace CCV.FractionCursor
open BuildCursor MixedCursor
open MixedCoefficients.Ports (pairB productB negB plusB mulB selectB)

set_option autoImplicit false

private def pair (num den : Plan Wire) : Plan Fraction :=
  chain num fun u => chain den fun v => skip ⟨u, v⟩

private theorem pair_models {z i : Nat} {p q : Plan Wire} {P Q : Sharing.Build Sharing.Bus}
    (hp : Models z i (BusOK z i) p P) (hq : Models z i (BusOK z i) q Q) :
    Models z i (FractionOK z i) (pair p q) (pairB P Q) :=
  hp.chain fun _ _ hu => hq.chain fun _ _ hv => skip_models ⟨hu, hv⟩

/-- The second row is also the fallback at every index beyond the dot product. -/
private theorem two_ok {z i : Nat} {x X y Y} (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    StageCursor.ColsOK z i (fun j => switch j 1 x y) (fun j => if j = 0 then X else Y) := by
  intro j
  have h : BusOK z i (switch j 1 x y) (if val z i j < 1 then X else Y) := switch_ok j 1 hx hy
  simpa only [Nat.lt_one_iff] using h

variable (alu : StageCursor.Alu)

private def product (w : E) (x y : Wire) : Plan Wire :=
  alu.zdot (w+2) 1 (fun _ => x) (fun _ => y)

private theorem product_models {z i : Nat} (w : E) {x X y Y}
    (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (product alu w x y) (productB (val z i w) X Y) :=
  alu.zdot_models (w+2) 1 (fun _ => hx) (fun _ => hy)

def neg : PairPlan := fun w zero x =>
  chain (alu.sub (cover (w+2)) (w+2) zero.num x.num) fun u => skip ⟨u, x.den⟩

theorem neg_models : Pairs (neg alu) negB := by
  intro z i w zero Z x X hz hx
  unfold neg negB
  exact (alu.sub_models (w+2) (cover_eq z i (w+2)) hz.num hx.num).chain fun _ _ hu =>
    skip_models ⟨hu, hx.den⟩

def plus : PairPlan := fun w x y =>
  pair (alu.zdot (w+2) 2 (fun j => switch j 1 x.num y.num) (fun j => switch j 1 y.den x.den))
    (product alu w x.den y.den)

theorem plus_models : Pairs (plus alu) plusB := by
  intro z i w x X y Y hx hy
  exact pair_models (alu.zdot_models (w+2) 2 (two_ok hx.num hy.num) (two_ok hy.den hx.den))
    (product_models alu w hx.den hy.den)

def mul : PairPlan := fun w x y =>
  pair (product alu w x.num y.num) (product alu w x.den y.den)

theorem mul_models : Pairs (mul alu) mulB := by
  intro z i w x X y Y hx hy
  exact pair_models (product_models alu w hx.num hy.num) (product_models alu w hx.den hy.den)

def select (w f : E) (x y : Fraction) : Plan Fraction :=
  pair (alu.choose (w+2) f x.num y.num) (alu.choose (w+2) f x.den y.den)

theorem select_models {z i : Nat} (w f : E) {x X y Y}
    (hx : FractionOK z i x X) (hy : FractionOK z i y Y) :
    Models z i (FractionOK z i) (select alu w f x y) (selectB (val z i w) (val z i f) X Y) :=
  pair_models (alu.choose_models (w+2) f hx.num hy.num) (alu.choose_models (w+2) f hx.den hy.den)

#print axioms neg_models
#print axioms plus_models
#print axioms mul_models
#print axioms select_models

end CCV.FractionCursor
