import CCV.MixedDigits.SourceBlock
import CCV.BuildCursor.Products

namespace CCV.MixedDigits.Scale
open Sharing IndexExpr BuildCursor MixedCoefficients.Ports Replay

/-- Every inner sum has positive height. The last adder's layout is
    independent of the operands, so its addresses can use zero placeholders. -/
def multiplier (J : E) : Merge :=
  let P := capacity J
  let w := 4*J+1
  ⟨mulSize P P w, fun b => (times P w 0 0 b).out, times P w⟩

private def mulRoots (j b : Nat) :=
  (timesB (Words.scaleHeight j) (width j) (fun _ => 0) (fun _ => 0) b).out

private theorem independent (h w b : Nat) (x y u v : Bus) :
    (timesB (h+1) w x y b).out = (timesB (h+1) w u v b).out := by
  simp only [timesB, mulWordB, seqB, parB, sumTreeB]
  rw [wordTreeB, wordTreeB]
  simp only [seqB, wordTreeB_size (addB_size (h+1) (2*w))]
  rfl

private theorem compatible (J : E) (z i : Nat) :
    Compatible z i J (multiplier J) (mulRoots (val z i J)) := by
  have hp := capacity_eval J z i
  have h0 : BusOK z i 0 (fun _ => 0) := fun _ => rfl
  refine ⟨?_, ?_, fun b => (times_models (4*J+1) hp h0 h0 b).out,
    fun hx hy => times_models (4*J+1) hp hx hy⟩
  · intro x y b
    rw [timesB_size]
    exact (mulSize_eq (4*J+1) hp hp).symm
  · intro x y b
    exact independent (2*width (val z i J)).log2 (width (val z i J)) b x y (fun _ => 0) (fun _ => 0)

def plan (B J : E) := pairPlan (multiplier J) B J

theorem plan_models (B J : E) (z i : Nat) :
    Models z i (PortOK z i) (plan B J) (scaleB (val z i B) (val z i J)) :=
  pair_models B (compatible J z i)

def powerProgram (c : Bool) := program 0 (treePlan (multiplier .param) .param c)

theorem power_uniform (c : Bool) :
    let p := powerProgram c
    LogUniform p.gen (fun j => dag j c) p.exponent p.budget := by
  exact BuildCursor.uniform (P := fun j => scalePowerB j c) (M := fun _ => 0)
    (Q := BusOK) (b := 0) (fun z i => tree_models c (compatible .param z i))
    (fun _ _ => rfl) (fun j => (scalePowerB_correct j c).safe)

/-- Stage and precision are closed short expressions of a common size parameter. -/
def atSize (e : Expr 0) (z : Nat) := e.eval z Fin.elim0

theorem lifted (e : Expr 0) (z i : Nat) : val z i e.wk = atSize e z :=
  e.eval_rename Fin.succ z Fin.elim0 _ (fun j => j.elim0)

def family (B J : Expr 0) (z : Nat) := graph (atSize B z) (atSize J z)
def code (B J : Expr 0) := program 0 (plan B.wk J.wk)

theorem family_models (B J : Expr 0) (z i : Nat) :
    Models z i (PortOK z i) (plan B.wk J.wk) (scaleB (atSize B z) (atSize J z)) := by
  have h := plan_models B.wk J.wk z i
  rwa [lifted, lifted] at h

theorem family_uniform (B J : Expr 0) (hb : ∀ z, 4 * atSize J z ≤ atSize B z) :
    let p := code B J
    LogUniform p.gen (family B J) p.exponent p.budget := by
  exact BuildCursor.uniform (P := fun z => scaleB (atSize B z) (atSize J z)) (M := fun _ => 0)
    (Q := PortOK) (b := 0) (family_models B J) (fun _ _ => rfl) (fun z => safe (hb z))

end CCV.MixedDigits.Scale
