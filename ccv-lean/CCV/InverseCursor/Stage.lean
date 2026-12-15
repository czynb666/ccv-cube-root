import CCV.InverseCursor.Base
import CCV.SeedCursor.Layout

namespace CCV.InverseCursor
open BuildCursor MixedCursor IndexExpr MixedRoots
open MixedCoefficients.Ports (Matrix)
open Sharing (Build parB seqB pureB)
open SeedCursor.Layout (wide scaleBit wide_eq scaleBit_eq)

set_option autoImplicit false

structure Outputs where
  zero : Fraction
  A : E → Mat
  Q : E → E → Mat

structure OutputsOK {k : Nat} (z i : Nat) (o : Outputs) (O : MixedKernel.Table k) : Prop where
  zero : FractionOK z i o.zero O.zero
  A : Table z i (MatOK z i) o.A O.A
  Q : Table z i (Table z i (MatOK z i)) o.Q O.Q

def termSize (B n : E) : E :=
  let w := Form.ofExpr B
  let N := Form.ofExpr n
  (Coeff.negative w N + Coeff.solve w N).term

theorem val_termSize (z i : Nat) (B n : E) :
    val z i (termSize B n) = MixedKernel.mkernelFromN (val z i B) (val z i n) :=
  (Coeff.negative (.ofExpr B) (.ofExpr n) + Coeff.solve (.ofExpr B) (.ofExpr n)).spec z (arg i)

variable {z i : Nat} (M : Matrices)

/-- The ordered quadratic block has one full row of kernels per outer lane. -/
private def batch (n N : E) (u : Fraction) (a : E → Plan Mat) (q : E → E → Plan Mat) : Plan Outputs :=
  chain (tabulate n N a) fun x =>
  chain (tabulate n (n*N) fun h => tabulate n N (q h)) fun y => skip ⟨u, x, y⟩

private theorem batch_models (k N : E) {u U a q} {S : Nat}
    {A : Nat → Build (Matrix (val z i k+1))} {Q : Nat → Nat → Build (Matrix (val z i k+1))}
    (hu : FractionOK z i u U) (hs : val z i N = S)
    (ha : ∀ h : E, Models z i (MatOK z i) (a h) (A (val z i h)))
    (hq : ∀ h w : E, Models z i (MatOK z i) (q h w) (Q (val z i h) (val z i w)))
    (sa : ∀ h b, (A h b).size = S) (sq : ∀ h w b, (Q h w b).size = S) :
    Models z i (OutputsOK z i) (batch (k+1) N u a q)
      (seqB (parB (val z i k+1) S A) fun x =>
       seqB (parB (val z i k+1) ((val z i k+1)*S) fun h => parB (val z i k+1) S (Q h)) fun y =>
       pureB (⟨U,x,y⟩ : MixedKernel.Table (val z i k))) := by
  subst S
  unfold batch
  refine Models.chain (R := Table z i (MatOK z i)) ?_ fun _ _ hx => ?_
  · exact tabulate_models ha (fun h _ => sa h)
  refine Models.chain (R := Table z i (Table z i (MatOK z i))) ?_ fun _ _ hy =>
    skip_models ⟨hu,hx,hy⟩
  refine tabulate_models (fun h => ?_) (fun _ _ _ => rfl)
  exact tabulate_models (hq h) (fun w _ => sq (val z i h) w)

def terms (B k : E) (g : Inputs) (d : Fraction) (v : Mat) : Plan Outputs :=
  let term := fun h => M.kernel B (k+1) g.zero g.parent d (g.basis h)
  batch (k+1) (termSize B (k+1)) g.zero (fun h => term h v) (fun h w => term h (g.basis w))

theorem terms_models (B k : E) {g d D v} {G : MixedKernel.Grid (val z i k)}
    {V : Matrix (val z i k+1)} (hg : InputsOK z i g G) (hd : FractionOK z i d D)
    (hv : MatOK z i v V) :
    Models z i (OutputsOK z i) (terms M B k g d v) (MixedKernel.termsB (val z i B) G D V) := by
  let term := fun h => MixedKernel.mkernelFromB (val z i B) G.zero G.parent D (G.basis h)
  have hs : val z i (termSize B (k+1)) = MixedKernel.mkernelFromN (val z i B) (val z i k+1) :=
    (val_termSize z i B (k+1)).trans (congrArg (MixedKernel.mkernelFromN (val z i B))
      (show val z i (k+1) = val z i k+1 from rfl))
  have ha (h : E) := M.kernel_models B (k+1) hg.zero hg.parent hd (hg.basis h) hv
  have hq (h w : E) := M.kernel_models B (k+1) hg.zero hg.parent hd (hg.basis h) (hg.basis w)
  dsimp only [terms, MixedKernel.termsB]
  exact batch_models k _ (A := fun h => term h V) (Q := fun h w => term h (G.basis w)) hg.zero hs
    ha hq
    (fun _ _ => MixedKernel.mkernelFrom_size ..) (fun _ _ _ => MixedKernel.mkernelFrom_size ..)

def table (B k : E) (g : Inputs) : Plan Outputs :=
  chain (M.det B (k+1) g.zero g.parent) fun d =>
  chain (M.inv B (k+1) g.zero g.parent d) (terms M B k g d)

theorem table_models (B k : E) {g} {G : MixedKernel.Grid (val z i k)} (hg : InputsOK z i g G) :
    Models z i (OutputsOK z i) (table M B k g) (MixedKernel.tableB (val z i B) G) := by
  unfold table MixedKernel.tableB
  refine (M.det_models B (k+1) hg.zero hg.parent).chain fun _ _ hd => ?_
  exact (M.inv_models B (k+1) hg.zero hg.parent hd).chain fun _ _ hv => terms_models M B k hg hd hv

variable (G : Grids)

def row (B W k p : E) (x : StageCursor.Cols) : Plan Outputs :=
  chain (G.grid B W k p x) (table M B k)

theorem row_models (B W k p : E) {x X} (hx : StageCursor.ColsOK z i x X) :
    Models z i (OutputsOK z i) (row M G B W k p x)
      (MixedKernel.rowB (val z i B) (val z i W) (val z i k) (val z i p) X) :=
  (G.grid_models B W k p hx).chain fun _ _ hg => table_models M B k hg

def prec (P k : E) := (Shape.precision (.ofExpr P) (.ofExpr k)).term

theorem val_prec (z i : Nat) (P k : E) :
    val z i (prec P k) = MixedBridge.precision (val z i P) (val z i k) :=
  (Shape.precision (.ofExpr P) (.ofExpr k)).spec z (arg i)

def stage (P k : E) := row M G (prec P k) (wide P k) k (scaleBit P k)

theorem stage_models (P k : E) {x X} (hx : StageCursor.ColsOK z i x X) :
    Models z i (OutputsOK z i) (stage M G P k x) (MixedKernel.stageB (val z i P) (val z i k) X) := by
  unfold MixedKernel.stageB
  rw [← val_prec z i P k, ← wide_eq P k z i, ← scaleBit_eq P k z i]
  exact row_models M G _ _ _ _ hx

#print axioms terms_models
#print axioms table_models
#print axioms row_models
#print axioms stage_models

end CCV.InverseCursor
