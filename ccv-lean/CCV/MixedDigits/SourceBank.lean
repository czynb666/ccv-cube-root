import CCV.MixedDigits.SourceUniform
import CCV.MixedDigits.Bank
import CCV.MixedDigits.ControlBit

namespace CCV.MixedDigits.Scale
open Sharing IndexExpr BuildCursor Replay

variable {z i : Nat}

private def zeroPlan : Plan (Wire × Wire) :=
  chain (BuildCursor.literal false) fun lo => chain (BuildCursor.literal true) fun hi =>
    skip (lo.wk, .iteLt (.var 0) 1 hi.wk lo.wk)

private theorem zero_models (z i : Nat) :
    Models z i (PortOK z i) zeroPlan MixedStatic.zeroPortB := by
  unfold zeroPlan MixedStatic.zeroPortB
  apply (literal_models z i false).chain
  intro lo L hl
  apply (literal_models z i true).chain
  intro hi H hh
  refine skip_models ⟨hl.broadcast, ?_⟩
  intro j
  change (if j < 1 then wireVal z i hi.wk j else wireVal z i lo.wk j) = (if j = 0 then H else L)
  rw [hh.broadcast j, hl.broadcast j]
  cases j <;> rfl

private def shortPlan (B X : E) :=
  straight (B+2) linear (fun _ j => Control.asLit (TreeCursor.Twig.digit X j))

private theorem short_models (B X : E) (z i : Nat) :
    Models z i (BusOK z i) (shortPlan B X) (shortB (val z i B) (val z i X)) := by
  refine straight_models (fun _ => (Nat.mul_one _).symm) ?_ ?_
  · intro b t
    refine (linear_ok b z i t).trans ?_
    change val z i b + t = val z i b + t*1
    rw [Nat.mul_one]
  · intro b j _
    rw [Control.asLit, GateExpr.eval, Control.eval_bit]
    change (if ((val z i X).testBit (val z i j)).toNat < 1 then Gate.lit false else .lit true) =
      padGate 0 (.lit ((val z i X).testBit (val z i j / 1))) (val z i j % 1)
    rw [Nat.div_one, Nat.mod_one]
    cases (val z i X).testBit (val z i j) <;> rfl

structure Wires where
  zero : Wire × Wire
  one : Wire × Wire
  dim : Wire × Wire
  scale : Wire × Wire

structure BankOK (z i : Nat) (w : Wires) (a : Bank) : Prop where
  zero : PortOK z i w.zero a.zero
  one : PortOK z i w.one a.one
  dim : PortOK z i w.dim a.dim
  scale : PortOK z i w.scale a.scale

/-- Mirrors `bankB`, including the common denominator of zero, one and dimension. -/
def bankPlan (B N J : E) : Plan Wires :=
  chain zeroPlan fun x => chain (shortPlan B 1) fun u => chain (shortPlan B N) fun v =>
  chain (plan B J) fun p => skip ⟨x, (u,x.2), (v,x.2), p⟩

theorem bank_models (B N J : E) (z i : Nat) :
    Models z i (BankOK z i) (bankPlan B N J) (bankB (val z i B) (val z i N) (val z i J)) := by
  change Models z i (BankOK z i) _ (seqB MixedStatic.zeroPortB fun x =>
    seqB (shortB (val z i B) 1) fun u => seqB (shortB (val z i B) (val z i N)) fun v =>
    seqB (MixedCoefficients.Ports.scaleB (val z i B) (val z i J)) fun p =>
      pureB ⟨x, ⟨u,x.den⟩, ⟨v,x.den⟩, p⟩)
  unfold bankPlan
  apply (zero_models z i).chain
  intro _ _ hx
  apply (short_models B 1 z i).chain
  intro _ _ hu
  apply (short_models B N z i).chain
  intro _ _ hv
  apply (plan_models B J z i).chain
  intro _ _ hp
  exact skip_models ⟨hx, ⟨hu, hx.2⟩, ⟨hv, hx.2⟩, hp⟩

def bankCode (B N J : Expr 0) := program 0 (bankPlan B.wk N.wk J.wk)

theorem bank_uniform (B N J : Expr 0) (hb : ∀ z, atSize N z + 4*atSize J z ≤ atSize B z) :
    let p := bankCode B N J
    LogUniform p.gen (fun z => fromInputs 0 (bankB (atSize B z) (atSize N z) (atSize J z)))
      p.exponent p.budget := by
  refine BuildCursor.uniform (P := fun z => bankB (atSize B z) (atSize N z) (atSize J z))
    (M := fun _ => 0) (a := bankPlan B.wk N.wk J.wk) (Q := BankOK) (b := 0) ?_ (fun _ _ => rfl) ?_
  · intro z i
    have h := bank_models B.wk N.wk J.wk z i
    rwa [lifted, lifted, lifted] at h
  · intro z
    exact (compile_spec (d := inputsDag 0) (x := []) (bank_spec (ρ := inputEnv []) (hb z))).2.1

end CCV.MixedDigits.Scale
