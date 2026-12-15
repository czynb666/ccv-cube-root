import CCV.StageCursor.Run
import CCV.BuildCursor.Uniform
import CCV.MuxCursor.Join

namespace CCV.StageCursor.Graph
open BuildCursor IndexExpr
open IndexExpr.Shape (dim)
open MuxCursor (Code)
open MuxCursor.Plan (closed eval_closed)
open RowLayout (inputs cost circuit terminal pins)

variable (S : Shape)

def front (z : Nat) := circuit (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z)
def source (z : Nat) := pins (dim S.n z) (terminal (dim S.w z) (dim S.n z) (dim S.m z))
def height (z : Nat) := BooleanValue.rounds (min (dim S.n z) (dim S.cap z))
def middle (z : Nat) := SeriesDag.Dynamic.runB (11*dim S.n z) (height S z) (source S z)

def base : E := closed (Sizes.front (.ofExpr S.w) (.ofExpr S.n) (.ofExpr S.m)).term
def count : E := closed (4096 * Sizes.blocks ((Form.ofExpr S.n).least (.ofExpr S.cap))).term
def rows : E := closed (11*S.n)

def signals : Masks :=
  let wire := Rows.maskBus (closed S.w) (closed S.n) (closed S.m)
  ⟨fun t => wire t 0, fun t => wire t 1, fun t u => wire t (2+u),
   fun t u => wire t (2+rows S+u),fun t u => wire t (2+rows S+rows S+u)⟩

theorem eval_base (z i : Nat) : val z i (base S) = (front S z).size := by
  unfold val base front
  rw [eval_closed,(RowLayout.size_exact ..).2]
  exact (Sizes.front (.ofExpr S.w) (.ofExpr S.n) (.ofExpr S.m)).spec z (fun _ => 0)

theorem eval_count (z i : Nat) : val z i (count S) = height S z := by
  unfold val count
  rw [eval_closed]
  exact (4096 * Sizes.blocks ((Form.ofExpr S.n).least (.ofExpr S.cap))).spec z (fun _ => 0)

theorem eval_rows (z i : Nat) : val z i (rows S) = 11*dim S.n z := eval_closed _ _ _

theorem signals_ok (z i : Nat) : MasksOK z i (signals S) (source S z) := by
  have hw (t u : E) : val z i (Rows.maskBus (closed S.w) (closed S.n) (closed S.m) t u) =
      RowLayout.maskBus (dim S.n z) (terminal (dim S.w z) (dim S.n z) (dim S.m z))
        (val z i t) (val z i u) := by
    unfold val
    rw [Rows.eval_maskBus,eval_closed,eval_closed,eval_closed]
    rfl
  exact ⟨fun t => hw t 0,fun t => hw t 1,fun t u => hw t (2+u),
    fun t u => (hw t (2+rows S+u)).trans (congrArg (RowLayout.maskBus (dim S.n z)
      (terminal (dim S.w z) (dim S.n z) (dim S.m z)) (val z i t))
      (congrArg (fun x => 2+x+val z i u) (eval_rows S z i))),
    fun t u => (hw t (2+rows S+rows S+u)).trans (congrArg (RowLayout.maskBus (dim S.n z)
      (terminal (dim S.w z) (dim S.n z) (dim S.m z)) (val z i t))
      (congrArg (fun x => 2+x+x+val z i u) (eval_rows S z i)))⟩

variable (A : Alu) (F : Mant) (G : Engine)

def block := run A F G (rows S) (count S) (signals S)

theorem block_models (z i : Nat) :
    Models z i (Table z i (PinOK z i)) (block S A F G) (middle S z) := by
  have h := run_models A F G (rows S) (count S) (signals_ok S z i)
  rw [eval_count,eval_rows] at h
  exact h

private theorem earlier {C : Replay.Dag} {a : Sharing.Build Sharing.Bus}
    {f : Sharing.Bus → Sharing.Build Sharing.Bus} {N M i : Nat}
    (h : Mantissa.Built C (Sharing.seqB a f) (N+M)) (ha : (a C.size).size = N)
    (hl : C.size ≤ i) (hi : i < C.size+N) :
    (Sharing.compile C (Sharing.seqB a f)).gate i = (a C.size).gate (i-C.size) := by
  have he := h.gate (i-C.size) (by omega)
  rw [Nat.add_sub_of_le hl] at he
  exact he.trans (ite_eq_left (show i-C.size < (a C.size).size by omega))

theorem boundary (z : Nat) : (front S z).size + (middle S z (front S z).size).size =
    MuxCursor.Graph.first S z := by
  unfold front middle source height
  rw [(RowLayout.size_exact ..).2,MuxCursor.Data.run_size]
  rfl

variable {S} {z i : Nat}

theorem middle_gate (hl : (front S z).size ≤ i) (hi : i < MuxCursor.Graph.first S z) :
    (S.family z).gate i = (middle S z (front S z).size).gate (i-(front S z).size) := by
  let n := dim S.n z
  let u := terminal (dim S.w z) n (dim S.m z)
  let f := fun a => Sharing.parB (2*n) (SeriesDag.Encoded.muxN (11*n))
    (fun t => SeriesDag.Encoded.muxB (11*n) (RowLayout.portBus n u t) a)
  have he : (middle S z (front S z).size).size = SeriesDag.Dynamic.runN (11*n) (height S z) := by
    unfold front middle source height
    rw [(RowLayout.size_exact ..).2,MuxCursor.Data.run_size]
  apply earlier (C := front S z) (a := middle S z) (f := f)
    (M := 2*n * SeriesDag.Encoded.muxN (11*n))
    (SeriesDag.Encoded.graph_built (dim S.w z) n (dim S.m z) (dim S.cap z)).1 he hl
  change i < (front S z).size + SeriesDag.Dynamic.runN (11*n) (height S z)
  rwa [← he, boundary]

theorem front_gate (hi : i < (front S z).size) : (S.family z).gate i = (front S z).gate i :=
  Sharing.extend_gate_old (front S z) (SeriesDag.Encoded.suffixB (dim S.w z) (dim S.n z)
    (dim S.m z) (dim S.cap z) (front S z).size) hi

def program (S : Shape) (A : Alu) (F : Mant) (G : Engine) (head : Code) :=
  MuxCursor.Graph.attach S (BuildCursor.attach (base S) (block S A F G) S.degree head)

def FrontSpec (S : Shape) (head : Code) (z : Nat) :=
  ∀ i, i < (front S z).size → head.Spec z i ((front S z).gate i)

theorem spec {head : Code} (hh : FrontSpec S head z) (hi : i < (S.family z).size) :
    (program S A F G head).Spec z i ((S.family z).gate i) := by
  apply MuxCursor.Graph.attach_spec _ (fun _ => rfl)
  intro hn
  have hu : i < MuxCursor.Graph.first S z := Nat.lt_of_not_ge fun he => hn ⟨he,hi⟩
  apply BuildCursor.attach_spec (block_models S A F G z i) (Nat.lt_of_lt_of_le hi (S.gates z))
  · rw [eval_base]
    exact fun hl _ => (middle_gate hl hu).symm
  · rw [eval_base,boundary]
    intro he
    have hl := he.resolve_right (Nat.not_le.mpr hu)
    rw [front_gate hl]
    exact hh i hl

theorem uniform {head : Code} (hh : ∀ z, FrontSpec S head z) :
    let a := program S A F G head
    Replay.LogUniform a.gen S.family a.exponent a.budget := by
  have h : S.degree ≤ (program S A F G head).radius :=
    Nat.le_trans ((MuxCursor.Graph.plan S).radius_le S.degree) (Code.select_left ..)
  exact (program S A F G head).uniform S.degree h S.gates S.inputs_le
    fun z _ hi => spec A F G (hh z) hi

#print axioms signals_ok
#print axioms block_models
#print axioms middle_gate
#print axioms spec
#print axioms uniform

end CCV.StageCursor.Graph
