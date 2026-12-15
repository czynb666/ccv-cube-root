import CCV.DraftCursor.Allocation
import CCV.DraftCursor.DecoderCode

namespace CCV.DraftCursor
open IndexExpr Replay
open IndexExpr.Shape (dim)
open MuxCursor.Plan (closed)

/-- Neither the particular permutations nor the output request occur here. -/
structure Plan where
  m : Expr 0
  n : Expr 0

namespace Plan
variable (P : Plan)

def M := dim P.m
def N := dim P.n
def sizeIn := P.n * P.m * widthE P.m
def sizeOut := P.n * P.m
def rowsE := P.m + P.m + P.m * P.m
def field := widthE P.m + widthE P.m + 1
def shape : Shape := ⟨P.field, P.rowsE, P.m + P.m, P.m * P.m⟩
def pre : Template Front.matrix :=
  ⟨Front.quote, P.m, P.n, P.sizeIn, Rows.inputs P.shape.w P.shape.n P.shape.m⟩
def post : Template Back.matrix :=
  ⟨Back.quote, P.m, P.n, P.sizeIn + 2 * P.rowsE, P.sizeOut⟩
def middle := graphSize P.shape.w P.shape.n P.shape.m P.shape.cap
def offset := P.pre.span + P.middle
def span := P.offset + P.post.span

def route : Expr 1 :=
  let j := Expr.idNo
  let t := closed P.sizeIn
  .iteLt j t j (closed P.pre.span + valuePin (closed P.shape.w) (closed P.shape.n)
    (closed P.shape.m) (closed P.shape.cap) (j-t))

theorem pre_driven : Driven (fun z => (first (P.M z) (P.N z)).net) P.pre.span :=
  P.pre.driven

theorem core_driven : Driven (fun z => core (P.M z)) P.middle :=
  ⟨fun z => eval_graphSize P.shape.w P.shape.n P.shape.m P.shape.cap z (fun _ => 0),
    StageCursor.program P.shape, StageCursor.all_gates P.shape⟩

theorem body_driven : Driven (fun z => body (P.M z) (P.N z)) P.offset :=
  Driven.join P.pre_driven P.core_driven (P.pre.tap .idNo)
    (fun z => (first (P.M z) (P.N z)).pin) (fun z j _ => P.pre.tap_eq .idNo z j)
    (fun z => contact_lt (P.M z) (P.N z))

theorem route_eq (z j : Nat) : P.route.eval z (arg j) = feed (P.M z) (P.N z) j := by
  rw [route, Expr.eval, closed_eq]
  change (if j < dim P.sizeIn z then j else (closed P.pre.span).eval z (arg j) +
    (valuePin (closed P.shape.w) (closed P.shape.n) (closed P.shape.m) (closed P.shape.cap)
      (Expr.idNo - closed P.sizeIn)).eval z (arg j)) = _
  have sub : (Expr.idNo - closed P.sizeIn).eval z (arg j) = j - dim P.sizeIn z := by
    change j - (closed P.sizeIn).eval z (arg j) = _
    rw [closed_eq]
  rw [closed_eq, P.pre_driven.span, eval_valuePin, closed_eq, closed_eq, closed_eq, closed_eq, sub]
  rfl

theorem post_driven : Driven (fun z => (last (P.M z) (P.N z)).net) P.post.span :=
  P.post.driven

theorem raw_driven : Driven (fun z => raw (P.M z) (P.N z)) P.span :=
  Driven.join P.body_driven P.post_driven P.route (fun z => feed (P.M z) (P.N z))
    (fun z j _ => P.route_eq z j) (fun z => feed_lt (P.M z) (P.N z))

def delayE :=
  let w := widthE P.m
  ((w+w+2).log + 2 + 1) + 1 + ((P.m*P.m).log + 2 + 1)

def depth := P.delayE + 1 + LayerCursor.Depth.formula P.shape.w P.shape.n P.shape.m P.shape.cap +
  1 + P.delayE

theorem depth_eq (z : Nat) : dim P.depth z = limit (P.M z) := by
  change delay (P.M z) + 1 +
    (LayerCursor.Depth.formula P.shape.w P.shape.n P.shape.m P.shape.cap).eval z (fun _ => 0) +
    1 + delay (P.M z) = _
  rw [LayerCursor.Depth.eval_formula]; rfl

def family (z : Nat) := net (P.M z) (P.N z)
def gates := Driven.count P.span P.depth

theorem net_driven : Driven P.family P.gates :=
  P.raw_driven.layer P.depth (fun z => limit (P.M z)) P.depth_eq

def root : Expr 1 := closed (Driven.upper P.span P.depth) +
  (closed P.offset + P.post.tap .idNo)

theorem root_eq (z p : Nat) : P.root.eval z (arg p) = pin (P.M z) (P.N z) p := by
  change (closed (Driven.upper P.span P.depth)).eval z (arg p) +
    ((closed P.offset).eval z (arg p) + (P.post.tap .idNo).eval z (arg p)) = _
  rw [closed_eq, P.raw_driven.upper_eq P.depth_eq, closed_eq, P.body_driven.span, P.post.tap_eq]
  rfl

#print axioms pre_driven
#print axioms core_driven
#print axioms body_driven
#print axioms route_eq
#print axioms raw_driven
#print axioms depth_eq
#print axioms net_driven
#print axioms root_eq

end Plan
end CCV.DraftCursor
