import CCV.MixedCursor.Static
import CCV.MixedCursor.Batch
import CCV.FractionCursor.Main
import CCV.AluCursor.Main
import CCV.TermCursor.Main
import CCV.InverseCursor.Main

namespace CCV.MixedCursor
open BuildCursor IndexExpr
open MixedBridge.Merge (combine Emit)
open MixedCoefficients.Ports (plusN plusB plus_size)

variable {z i : Nat}

private def plusCost (b : E) := (MixedRoots.Coeff.plus (.ofExpr b)).term

def combinePlan (F : Fractions) (n b N : E) (x : Sys Fraction) (make : E → Column → Plan Fraction) :=
  let t := N + plusCost b
  chain (tabulate n (n*t) fun u => tabulate n t fun r =>
    chain (make u (.A r)) (F.plus b (x.A u r))) fun A =>
  chain (tabulate n (n*(n*N)) fun u => tabulate n (n*N) fun r =>
    tabulate n N fun l => make u (.Q r l)) fun Q =>
  skip (Sys.mk x.u A Q)

theorem combine_models (F : Fractions) (n b N : E) {x X} (hx : PortsOK z i x X)
    {make : E → Column → Plan Fraction} {fn : Emit}
    (hf : ∀ u c, Models z i (FractionOK z i) (make u c) (fn (val z i u) (c.eval z i)))
    (hs : ∀ u c s, (fn u c s).size = val z i N) :
    Models z i (PortsOK z i) (combinePlan F n b N x make)
      (combine (val z i n) (val z i b) (val z i N) X fn) := by
  let t := N + plusCost b
  have ht : val z i t = val z i N + plusN (val z i b) :=
    congrArg (val z i N + ·) ((MixedRoots.Coeff.plus (.ofExpr b)).spec z (arg i))
  dsimp only [combine,combinePlan]
  rw [← ht]
  let R := Table z i (FractionOK z i)
  refine Models.chain (R := Table z i R) ?_ ?_
  · refine more (n := n) (t := t) (fun u => ?_)
    refine tabulate_models (n := t) (fun r => ?_) ?_
    · exact (hf u (.A r)).chain fun _ _ hy => F.plus_models b (hx.A u r) hy
    · intro j _ s
      simp only [Sharing.seqB,plus_size,hs,ht]
  intro A _ hA
  refine Models.chain (R := Table z i (Table z i R)) ?_ ?_
  · refine more (n := n) (t := n*N) (fun u => ?_)
    refine more (n := n) (t := N) (fun r => ?_)
    exact tabulate_models (n := N) (fun l => hf u (.Q r l)) (fun _ _ _ => hs ..)
  exact fun _ _ hQ => skip_models ⟨hx.u,hA,hQ⟩

def allot (e : Nat) (m P k : E) :=
  ((MixedRoots.Front.inputs (.ofExpr m) (.ofExpr P) (.ofExpr (k+1))).term + 2).powC e

theorem allot_eq (e : Nat) (m P k : E) :
    val z i (allot e m P k) = FullGraph.allot e (val z i m) (val z i P) (val z i k) := by
  unfold val allot
  rw [Expr.eval_powC]
  exact congrArg (fun u => (u+2)^e) (MixedRoots.Front.eval_inputs (.ofExpr m) (.ofExpr P)
    (.ofExpr (k+1)) z (arg i))

def produceWith (F : Fractions) (D : Emitter) (L : Lookup) (M : Inverse)
    (e : Nat) (m P k j : E) (p : Panel) (x : Wire) :=
  let n := (MixedRoots.Shape.variables (.ofExpr P) (.ofExpr (k+1))).term
  let b := (MixedRoots.Shape.precision (.ofExpr P) (.ofExpr k)).term
  let N := (MixedRoots.Coeff.route (.ofExpr m) (.ofExpr P) (.ofExpr k)).term
  chain (reserve (allot e m P k) (static L D m P k j p)) fun t =>
    combinePlan F n b N t (M.flat m P k p x)

theorem produceWith_models (F : Fractions) (D : Emitter) (L : Lookup) (M : Inverse)
    (e : Nat) (m P k j : E) {p Q x X} (hn : 3 ≤ val z i k+1) (hp : PanelOK z i p Q)
    (hx : BusOK z i x X) :
    Models z i (PortsOK z i) (produceWith F D L M e m P k j p x)
      (FullGraph.produce e (val z i m) (val z i P) (val z i k) Q (val z i j) X) := by
  let n := (MixedRoots.Shape.variables (.ofExpr P) (.ofExpr (k+1))).term
  let b := (MixedRoots.Shape.precision (.ofExpr P) (.ofExpr k)).term
  let N := (MixedRoots.Coeff.route (.ofExpr m) (.ofExpr P) (.ofExpr k)).term
  have hv : val z i n = MixedSchedule.variables (val z i P) (val z i k+1) :=
    MixedRoots.Shape.eval_variables (.ofExpr P) (.ofExpr (k+1)) z (arg i)
  have hb : val z i b = MixedBridge.precision (val z i P) (val z i k) :=
    MixedRoots.Shape.eval_precision (.ofExpr P) (.ofExpr k) z (arg i)
  have hr : val z i N = MixedInvRoute.routeN (val z i m) (val z i P) (val z i k) :=
    MixedRoots.Coeff.eval_route (.ofExpr m) (.ofExpr P) (.ofExpr k) z (arg i)
  have h := reserve_models (allot e m P k) (static_models L D m P k j hn hp)
  rw [allot_eq] at h
  unfold FullGraph.produce produceWith
  refine h.chain fun _ _ ht => ?_
  rw [← hv,← hb,← hr]
  exact combine_models F n b N ht
    (fn := MixedInvRoute.flatB (val z i m) (val z i P) (val z i k) id Q X)
    (fun u c => M.models m P k u c hn hp hx) (fun _ _ _ => (MixedInvRoute.flat_size ..).trans hr.symm)

def produce (L : Lookup) :=
  let a := AluCursor.alu
  let f := FractionCursor.fractions a
  produceWith f (TermCursor.emitter f) L (InverseCursor.inverse a f L)

theorem produce_models (L : Lookup) (e : Nat) (m P k j : E) {p Q x X}
    (hn : 3 ≤ val z i k+1) (hp : PanelOK z i p Q) (hx : BusOK z i x X) :
    Models z i (PortsOK z i) (produce L e m P k j p x)
      (FullGraph.produce e (val z i m) (val z i P) (val z i k) Q (val z i j) X) := by
  unfold produce
  exact produceWith_models _ _ _ _ e m P k j hn hp hx

#print axioms combine_models
#print axioms produceWith_models
#print axioms produce_models

end CCV.MixedCursor
