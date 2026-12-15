import CCV.StageCursor.Operators

namespace CCV.MantCursor
open BuildCursor StageCursor IndexExpr Sharing
open SeriesDag hiding Alu

private def pickStride (B m : E) : Form 1 :=
  Form.ofExpr m * Sizes.choose (.ofExpr B) + Sizes.zsum (.ofExpr B) (.ofExpr m)

private def routeStride (B m : E) : Form 1 :=
  let n := pickStride B m
  Form.ofExpr m * n + n

/-- Use the symbolic stride for addresses and its denotation for the builder. -/
private theorem tabulate_cols {z i : Nat} {k : E} (n : Form 1)
    {f : E → Plan Wire} {F : Nat → Build Bus}
    (each : ∀ t, Models z i (BusOK z i) (f t) (F (val z i t)))
    (size : ∀ t b, (F t b).size = n.val z (arg i)) :
    Models z i (ColsOK z i) (tabulate k n.term f) (parB (val z i k) (n.val z (arg i)) F) := by
  rw [← n.spec z (arg i)]
  exact tabulate_models each fun t _ b => (size t b).trans (n.spec z (arg i)).symm

private theorem pick_size (B m b : Nat) (q x : Bus) (v : Mantissa.Lines) :
    (Dynamic.pickB B m q x v b).size = Dynamic.pickN B m := by
  simp only [Dynamic.pickB, Dynamic.pickN, seqB, parB, zsumB, zsumN, sumTreeB_size]

def pick (a : Alu) (B m : E) (q : E → E) (x : Wire) (v : Cols) : Plan Wire :=
  chain (tabulate m (Sizes.choose (.ofExpr B)).term fun j => a.choose B (q j) (v j) x)
    (a.zsum B m)

theorem pick_models (a : Alu) {z i : Nat} (B m : E) {q Q x X v V}
    (hq : Table z i (PinOK z i) q Q) (hx : BusOK z i x X) (hv : ColsOK z i v V) :
    Models z i (BusOK z i) (pick a B m q x v) (Dynamic.pickB (val z i B) (val z i m) Q X V) := by
  unfold pick Dynamic.pickB
  refine Models.chain (R := ColsOK z i) ?_ (fun _ _ h => a.zsum_models B m h)
  refine tabulate_cols (Sizes.choose (.ofExpr B)) ?_ (fun _ b => chooseB_size _ _ _ _ b)
  intro j
  have e : val z i (q j) = Q (val z i j) := hq j
  rw [← e]
  exact a.choose_models B (q j) (hv j) hx

private theorem route_size (B m t b : Nat) (p : Pins) (x : Bus) (g : Matrix) :
    (Dynamic.routeB B m p x g t b).size = Dynamic.routeN B m := by
  simp only [Dynamic.routeB, Dynamic.routeN, seqB, parB, pick_size]

def route (a : Alu) (B m : E) (p : Masks) (x : Wire) (g : Grid) (t : E) : Plan Wire :=
  chain (tabulate m (pickStride B m).term fun j => pick a B m (p.rhs t) x (g j))
    (pick a B m (p.lhs t) x)

theorem route_models (a : Alu) {z i : Nat} (B m : E) {p P x X g G}
    (hp : MasksOK z i p P) (hx : BusOK z i x X) (hg : GridOK z i g G) (t : E) :
    Models z i (BusOK z i) (route a B m p x g t)
      (Dynamic.routeB (val z i B) (val z i m) P X G (val z i t)) := by
  unfold route Dynamic.routeB
  refine Models.chain (R := ColsOK z i) ?_ (fun _ _ h => pick_models a B m (hp.lhs t) hx h)
  exact tabulate_cols (pickStride B m) (fun j => pick_models a B m (hp.rhs t) hx (hg j))
    (fun _ b => pick_size _ _ b _ _ _)

def routes (a : Alu) (B m : E) (p : Masks) (x : Wire) (g : Grid) : Plan Cols :=
  tabulate m (routeStride B m).term (route a B m p x g)

theorem routes_models (a : Alu) {z i : Nat} (B m : E) {p P x X g G}
    (hp : MasksOK z i p P) (hx : BusOK z i x X) (hg : GridOK z i g G) :
    Models z i (ColsOK z i) (routes a B m p x g)
      (Sharing.parB (val z i m) (Dynamic.routeN (val z i B) (val z i m))
        (Dynamic.routeB (val z i B) (val z i m) P X G)) :=
  tabulate_cols (routeStride B m) (route_models a B m hp hx hg)
    (fun t b => route_size _ _ t b _ _ _)

#print axioms pick_models
#print axioms route_models
#print axioms routes_models

end CCV.MantCursor
