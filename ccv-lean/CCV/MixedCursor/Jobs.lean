import CCV.MixedCursor.Tree
import CCV.MixedDigits.Opcode
import CCV.MixedDigits.Shape

namespace CCV.MixedCursor
open BuildCursor IndexExpr
open MixedStatic (column)

variable {z i : Nat}

def inspect (m P k p r u : E) : MixedDigits.Path.Sym 1 := fun _ d path =>
  let c := r-1
  let kind := Expr.iteLt r 1 0 1
  MixedDigits.Labels.feed k P p c d path (MixedDigits.Labels.decode m P k c kind u)

private theorem col_eq (r : E) : val z i (r-1) = MixedDigits.Path.col (column (val z i r)) := by
  change val z i r - 1 = _
  cases val z i r <;> rfl

private theorem kind_eq (r : E) : val z i (.iteLt r 1 0 1) = MixedDigits.Labels.mode (column (val z i r)) := by
  change (if val z i r < 1 then 0 else 1) = _
  cases val z i r <;> rfl

theorem inspect_ok (m P k p r u : E) : MixedDigits.Path.Reads z (arg i) (inspect m P k p r u)
    (MixedDigits.job (val z i m) (val z i P) (val z i k) (val z i p) (column (val z i r)) (val z i u)) := by
  intro _ d path _
  have hd := MixedDigits.Labels.decoded (z := z) (s := arg i) m P k (r-1) (.iteLt r 1 0 1) u
    (column (val z i r)) (col_eq r) (kind_eq r)
  exact MixedDigits.Labels.eval_feed (z := z) (s := arg i) (K := k) (r := r-1) P p d path _
    (column (val z i r)) (MixedDigits.Labels.picked (val z i m) (val z i P) (val z i k)
      (column (val z i r)) (val z i u)) rfl (col_eq r) hd

def reader : Reader := ⟨inspect,fun m P k p r u _ => inspect_ok m P k p r u⟩

def lanes (m P k : E) := (MixedDigits.Shape.count (.ofExpr m) (.ofExpr P) (.ofExpr (k+1))).term
def volume (W k : E) := (MixedDigits.Shape.allocation (.ofExpr W) (.ofExpr (k+1)) MixedDigits.levels).term

theorem lanes_eq (m P k : E) : val z i (lanes m P k) =
    MixedDigits.Dictionary.count (val z i m) (val z i P) (val z i k+1) :=
  (MixedDigits.Shape.count (.ofExpr m) (.ofExpr P) (.ofExpr (k+1))).spec z (arg i)

theorem volume_eq (W k : E) : val z i (volume W k) =
    MixedDigits.Term.cost (val z i W) (val z i k+1) MixedDigits.levels :=
  ((MixedDigits.Shape.allocation (.ofExpr W) (.ofExpr (k+1)) MixedDigits.levels).spec z (arg i)).trans
    (MixedDigits.Shape.allocation_eq (.ofExpr W) (.ofExpr (k+1)) MixedDigits.levels z (arg i))

def jobs (D : Emitter) (m P k W : E) (a : MixedDigits.Scale.Wires) (p r : E) :=
  tabulate (lanes m P k) (volume W k) fun u =>
    D.emit W (k+1) a MixedDigits.levels (inspect m P k p r u)

theorem jobs_models (D : Emitter) (m P k W p r : E) {a A}
    (hn : 3 ≤ val z i k+1) (ha : MixedDigits.Scale.BankOK z i a A) :
    Models z i (Table z i (FractionOK z i)) (jobs D m P k W a p r)
      (MixedDigits.jobsB (val z i m) (val z i P) (val z i k) (val z i W) A
        (val z i p) (column (val z i r))) := by
  unfold jobs MixedDigits.jobsB
  have h := volume_eq (z := z) (i := i) W k
  rw [← lanes_eq (z := z) (i := i) m P k, ← h]
  exact tabulate_models (fun u => D.models W (k+1) MixedDigits.levels rfl hn ha
    (inspect_ok m P k p r u)) (fun _ _ _ => (MixedDigits.Term.emit_size ..).trans h.symm)

#print axioms reader
#print axioms inspect_ok
#print axioms jobs_models

end CCV.MixedCursor
