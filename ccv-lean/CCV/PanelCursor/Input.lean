import CCV.PanelCursor.Lookup
import CCV.PanelCursor.Schedule
import CCV.MixedCursor.Ends

namespace CCV.PanelCursor
open IndexExpr BuildCursor

def template (m P N : E) : RowCursor.Term 1 :=
  schedule m P N (Lookup.layer m P N) (Lookup.row m P N) (Lookup.col m P N)

/-- No dimensions are evaluated at compile time. They share the gate-number
    register with the expressions which decode the layer, lane and slot. -/
def code (m P N : E) : Nat → MuxCursor.Code := Lookup.emit m P N (template m P N)

variable {z i r : Nat}

theorem query_spec (m P N : E) (hi : i < (z+2)^r) :
    (code m P N r).Spec z i ((Lookup.layout m P N z i).query i) :=
  Lookup.query_spec m P N (template m P N) hi
    (eval_schedule m P N (Lookup.layer m P N) (Lookup.row m P N) (Lookup.col m P N) z (arg i))

theorem spec (m P N : E) (hi : i < (z+2)^r) :
    let C := MixedInput.circuit (val z i m) (val z i P) (val z i N)
    i < C.size → (code m P N r).Spec z i (C.gate i) := by
  intro C hc
  have hg : C.gate i = (Lookup.layout m P N z i).query i :=
    ((MixedInput.resources (val z i m) (val z i P) (val z i N)).2.2.2 i hc).2
  rw [hg]
  exact query_spec m P N hi

def input : MixedCursor.Input where
  code := code
  spec := spec

#print axioms query_spec
#print axioms spec
#print axioms input
end CCV.PanelCursor
