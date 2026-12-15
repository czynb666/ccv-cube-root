import CCV.FullGraph.Packet
import CCV.MixedCursor.Source
import CCV.ProbeCursor.Lookup
import CCV.LayerCursor.Lift

namespace CCV.FullGraph.Packet
open IndexExpr Replay
open IndexExpr.Shape (dim)
open BuildCursor (val)

def level (e d : Nat) := (Form.ofExpr (ceiling d)).least (.ofExpr (span e))
def extent (e d : Nat) := ((level e d + 1) * Form.ofExpr (span e)).term
def top (e d : Nat) := (level e d * Form.ofExpr (span e)).term
def rank (e d : Nat) := max 7 (max ((span e).degree 0) ((extent e d).degree 0))

variable {m P k e c i : Nat} (hn : 3 ≤ k+1)

theorem extent_eq (e d m P : Nat) :
    dim (extent e d) (pack m P k) = (net hn e d m P).size := by
  let z := pack m P k
  have h : dim (extent e d) z = (min (dim (ceiling d) z) (dim (span e) z) + 1) * dim (span e) z :=
    ((level e d+1)*Form.ofExpr (span e)).spec z (fun _ => 0)
  unfold z at h
  rw [h,span_eq hn,ceiling_eq]; rfl

theorem top_eq (e d m P : Nat) : dim (top e d) (pack m P k) =
    BooleanGraph.height (graph hn e m P) (d * order m P (k+1)) * (graph hn e m P).size := by
  let z := pack m P k
  have h : dim (top e d) z = min (dim (ceiling d) z) (dim (span e) z) * dim (span e) z :=
    (level e d * Form.ofExpr (span e)).spec z (fun _ => 0)
  unfold z at h
  rw [h,span_eq hn,ceiling_eq]; rfl

theorem small (u : Expr 0) (z r : Nat) (hr : u.degree 0 ≤ r) : dim u z ≤ (z+2)^r :=
  Nat.le_of_lt (u.small_of_bound 0 z (fun _ => 0) (fun j => Fin.elim0 j)
    (Nat.pow_le_pow_right (by omega) hr)).lt

theorem net_bound (e d m P : Nat) : (net hn e d m P).size ≤ (pack m P k+2)^rank e d := by
  rw [← extent_eq]
  exact small _ _ _ (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))

theorem input_bound (e d m P : Nat) : (net hn e d m P).inputs ≤ (pack m P k+2)^rank e d := by
  have hm := small (span e) (pack m P k) (rank e d)
    (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
  rw [span_eq hn] at hm
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right (MixedInput.inputs m P (k+1)) (MixedInput.cost ..))
    (Nat.le_add_right _ (FullGraph.body hn e m P (MixedInput.circuit m P (k+1)).size).size)) hm

theorem wk (a : Expr 0) (z i : Nat) : val z i a.wk = dim a z := by
  rw [val,Expr.eval_wk]
  exact congrArg (fun s => a.eval z s) (funext fun j => Fin.elim0 j)

def source (e d : Nat) := MixedCursor.source ProbeCursor.lookup e external.wk records.wk atoms.wk (rank e d)
def program (e d : Nat) := LayerCursor.Recode.lift (source e d) (span e) (rank e d)

theorem source_spec (hb : Budget e c) (d : Nat) (hi : i < (graph hn e m P).size) :
    (source e d).Spec (pack m P k) i ((graph hn e m P).gate i) := by
  obtain ⟨hm,hp,hk⟩ := decode m P k
  have h := MixedCursor.source_spec (z := pack m P k) (i := i) (r := rank e d)
    ProbeCursor.lookup e external.wk records.wk atoms.wk hb
  rw [wk,wk,wk,hm,hp,hk] at h
  have hs := small (span e) (pack m P k) (rank e d)
    (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
  rw [span_eq hn] at hs
  exact h hn (Nat.lt_of_lt_of_le hi hs) hi

theorem gate (hb : Budget e c) (d : Nat) (hi : i < (net hn e d m P).size) :
    (program e d).Spec (pack m P k) i ((net hn e d m P).gate i) := by
  let C := graph hn e m P
  have hj : i % C.size < C.size := by
    change i < _ * C.size at hi
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun he => by rw [he,Nat.mul_zero] at hi; omega)
  have h := LayerCursor.Recode.spec (source e d) (span e) (rank e d)
    (g := C.gate (i%C.size)) (Nat.lt_of_lt_of_le hi (net_bound hn e d m P))
  rw [span_eq hn] at h
  exact h (source_spec hn hb d hj)

#print axioms extent_eq
#print axioms net_bound
#print axioms input_bound
#print axioms source_spec
#print axioms gate

end CCV.FullGraph.Packet
