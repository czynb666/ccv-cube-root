import CCV.Mantissa.Pipeline
import CCV.BooleanValue

namespace CCV.Mantissa
open Model Lift Lift.Scalar BooleanValue

def parents : Defect.Gate → Option (Nat × Nat)
  | .avg i j _ => some (i,j)
  | _ => none

def rowPair : Row lang → Option (Nat × Nat)
  | .bin _ i j => some (i,j)
  | _ => none

theorem half_circuit (rs : List (Row lang)) : Half (circuit rs) rs.length := by
  intro i hi a c p he
  rw [gate_eq (List.getElem?_eq_getElem hi)] at he
  generalize rs[i] = r at he
  cases r <;> cases he
  rfl

/-- Only the addresses of binary rows matter for the weight and update circuit. -/
private def Same (a b : Lift.Net lang) : Prop :=
  a.rows.map rowPair = b.rows.map rowPair ∧ a.ports = b.ports

private theorem Same.append {a b : Lift.Net lang} (h : Same a b)
    (x y : Nat → Bool) (g : BGate) :
    Same (a.append g.refs (emit x g)) (b.append g.refs (emit y g)) := by
  have len : a.rows.length = b.rows.length := by
    simpa only [List.length_map] using congrArg List.length h.1
  cases g <;> simp [Same, Lift.Net.append, emit, meetExpr, joinExpr, Block.flatten,
    appendOne, Lift.Expr.flatten, h.1, h.2, len, rowPair]

private theorem same_extend (x y : Nat → Bool) (gs : List BGate) {a b : Lift.Net lang}
    (h : Same a b) : Same (extendNet BGate.refs (emit x) a gs) (extendNet BGate.refs (emit y) b gs) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih => exact ih (h.append x y g)

private theorem parent_rows (rs : List (Row lang)) (i : Nat) :
    parents (circuit rs i) = ((rs.map rowPair)[i]?).join := by
  rw [List.getElem?_map, circuit]
  cases e : rs[i]? with
  | none => rfl
  | some r => cases r <;> rfl

theorem static_layout (x y : Nat → Bool) (gs : List BGate) :
    let a := net x gs
    let b := net y gs
    a.rows.length = b.rows.length ∧ a.ports = b.ports ∧
      ∀ i, parents (circuit a.rows i) = parents (circuit b.rows i) := by
  have h : Same (net x gs) (net y gs) :=
    same_extend x y gs (a := .empty) (b := .empty) ⟨rfl,rfl⟩
  dsimp only
  refine ⟨by rw [row_count, row_count],h.2,?_⟩
  intro i
  rw [parent_rows, parent_rows, h.1]

private theorem same_lane {g f : Defect.Gate} (he : parents g = parents f)
    (w B i : Nat) (u : Lines) (z : Sharing.Bus) :
    weightLaneB w B i u z g = weightLaneB w B i u z f := by
  cases g <;> cases f <;> simp only [parents, Option.some.injEq, Prod.mk.injEq] at he
    <;> first | contradiction | (obtain ⟨rfl,rfl⟩ := he; rfl) | rfl

theorem static_circuit {G F : Defect.Net} (he : ∀ i, parents (G i) = parents (F i))
    (m h : Nat) (p : Engine) : circuitB G m h p = circuitB F m h p := by
  have hw (B j : Nat) (s : Bank) : weightsB G m B j s = weightsB F m B j s := by
    unfold weightsB
    apply congrArg (Sharing.seqB (shiftBankB m B j s))
    funext u
    apply congrArg (Sharing.seqB (Sharing.zeroB B))
    funext z
    apply congrArg (Sharing.parB m (thetaN (alignWidth B j) B))
    funext i
    exact same_lane (he i) _ _ _ _ _
  have hr (B j : Nat) : roundB G m B j p = roundB F m B j p := by
    funext s
    rw [roundB, roundB, hw]
  have hb (B j : Nat) : bankB G m B p j = bankB F m B p j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [bankB, bankB, ih, hr]
  rw [circuitB, circuitB, hb]

/-- No data assignment is passed to this constructor. Source signs enter only
    through the separately supplied integer-series circuit. -/
def scalarB (cap : Nat) (gs : List BGate) (p : Engine) : Sharing.Build Sharing.Bus :=
  let a := net (fun _ => false) gs
  circuitB (circuit a.rows) a.rows.length (rounds cap) p

theorem scalarB_eq (cap : Nat) (gs : List BGate) (p : Engine) (x : Nat → Bool) :
    scalarB cap gs p = circuitB (circuit (net x gs).rows) (net x gs).rows.length (rounds cap) p := by
  obtain ⟨hl,_,he⟩ := static_layout (fun _ => false) x gs
  dsimp only [scalarB]
  rw [hl,static_circuit he]

#print axioms half_circuit
#print axioms static_layout
#print axioms static_circuit
#print axioms scalarB_eq

end CCV.Mantissa
