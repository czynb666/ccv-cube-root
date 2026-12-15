import CCV.DraftCursor.Decoder
import CCV.DraftCursor.BandCode

namespace CCV.DraftCursor
open IndexExpr Registers
open IndexExpr.Shape (dim)
open MuxCursor.Plan (closed)

def widthE {v : Nat} (m : Expr v) := (m+2).log + 1

structure Template (f : Matrix) where
  quote : Quote f
  m : Expr 0
  n : Expr 0
  inputs : Expr 0
  count : Expr 0

namespace Template
variable {f : Matrix} (P : Template f)

def realize (z : Nat) : Decoder := ⟨f, dim P.m z, dim P.n z, dim P.inputs z, dim P.count z⟩

def inner : Layout :=
  let w := widthE P.m
  let s := P.m * P.m
  ⟨true, P.inputs, P.count * s, w+w+2,
    fun i k => P.quote.code (closed P.m) (closed P.n) (i/closed s) (i%closed s) k⟩

def outer : Layout :=
  let s := P.m * P.m
  ⟨false, P.count * s, P.count, s, fun p a => 2 + 2*(p*closed s+a) + 1⟩

def span := P.inner.span + P.outer.span
def tap (j : Expr 1) := closed P.inner.span + P.outer.tap j

theorem inner_ok (z : Nat) : P.inner.Encodes z (P.realize z).inner := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro i k x
  let s := P.m * P.m
  change (P.quote.code (closed P.m) (closed P.n) (i/closed s) (i%closed s) k).eval z x = _
  rw [P.quote.spec, closed_eq, closed_eq]
  change f (dim P.m z) (dim P.n z) (i.eval z x / (closed s).eval z x)
    (i.eval z x % (closed s).eval z x) (k.eval z x) = _
  rw [closed_eq]; rfl

theorem outer_ok (z : Nat) : P.outer.Encodes z (P.realize z).outer := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro p a x
  let s := P.m * P.m
  change 2 + 2*(p.eval z x * (closed s).eval z x + a.eval z x) + 1 = _
  rw [closed_eq]; rfl

theorem driven : Driven (fun z => (P.realize z).net) P.span :=
  Driven.join (P.inner.driven P.inner_ok) (P.outer.driven P.outer_ok) (P.inner.tap .idNo)
    (fun z => (P.realize z).inner.pin) (fun z j _ => (P.inner_ok z).tap .idNo j)
    (fun z => (P.realize z).wire_lt)

theorem tap_eq (j : Expr 1) (z i : Nat) :
    (P.tap j).eval z (arg i) = (P.realize z).pin (j.eval z (arg i)) := by
  change (closed P.inner.span).eval z (arg i) + (P.outer.tap j).eval z (arg i) = _
  rw [closed_eq, (P.inner_ok z).span, (P.outer_ok z).tap]; rfl

#print axioms driven
#print axioms tap_eq

end Template
end CCV.DraftCursor
