import CCV.TreeCursor.Shape
import CCV.TreeCursor.Twig

namespace CCV.TreeCursor.Shape
open Registers Replay Sharing IndexExpr Patch

variable (s : Shape)

def early : Expr 1 := .iteLt .idNo s.prefixLen 1 (.iteLt s.layer 1 1 0)

def seed : GateExpr 6 :=
  let L := lift s.prefixLen
  .branch (.var 0) L (.inp (.var 0))
    (Twig.readVar L (.var 3) L (lift (s.lane % s.prefixLen)) (.var 3) (.var 4) (.var 5))

def square : Patch where
  conj := false
  len := 2 * s.n.wk
  cells := s.cells
  base := s.base
  pos := s.pos
  bypass := s.early
  direct := s.seed
  leaf := Twig.compose (lift s.w.wk) (lift s.n.wk) (lift s.m.wk) (lift s.layer)
    (lift s.row) (lift s.col) (.var 2) (.var 3) (.var 4) (.var 5)

def link (z t u r : Nat) : Words.Expr :=
  let prev := RowLayout.prev (s.W z) (s.N z) (s.M z) (t-1)
  let pitch := RowLayout.pitch (s.N z)
  .and (prev (u / pitch) r) (prev r (u % pitch))

theorem eval_early (z i : Nat) : s.square.bypass.eval z (arg i) =
    if i < (s.table z).inputs then 1 else if s.layer.eval z (arg i) < 1 then 1 else 0 := by
  rw [← eval_prefix s z i]
  rfl

theorem eval_len (z i : Nat) : s.square.len.eval z (arg i) = 2 * s.N z :=
  congrArg (2 * ·) (eval_closed s.n z (arg i))

theorem eval_lift_frame (e : Expr 1) (z i m off c b j : Nat) :
    (lift e).eval z (frame i m off c b j) = e.eval z (arg i) := eval_lift ..

variable {s} {z i t u j : Nat}

theorem input_matches (hi : i < (s.table z).inputs) : s.square.Matches z i (.inp i) := by
  refine .direct (by rw [eval_early, ite_eq_left hi]; decide) ?_
  change s.seed.eval z (s.square.startFrame z i) = _
  rw [seed, GateExpr.eval, startFrame, eval_lift_frame, eval_prefix, ite_eq_left (by exact hi)]
  rfl

private theorem seed_slot (s : Shape) (z : Nat) (x : Bank 6)
    (no : ¬x 0 < (s.table z).inputs) (hc : x 3 = slots (s.table z).height) :
    s.seed.eval z x = slot ((s.table z).wire (s.table z).inputs id) (s.table z).height
      (Encoding.Circuit.clip (s.table z).inputs
        (.var (s.lane.eval z (arg (x 0)) % (s.table z).inputs))) (x 4) (x 5) := by
  have eL : (lift s.prefixLen).eval z x = (s.table z).inputs :=
    (eval_lift ..).trans (s.eval_prefix z (x 0))
  have eU : (lift (s.lane % s.prefixLen)).eval z x =
      s.lane.eval z (arg (x 0)) % (s.table z).inputs := by
    rw [eval_lift, ← s.eval_prefix z (x 0)]
    rfl
  have ec : (Expr.var 3).eval z x = slots (s.table z).height := hc
  have h := Twig.tracks_readVar (lift s.prefixLen) (.var 3) (lift s.prefixLen)
    (lift (s.lane % s.prefixLen)) z x (s.table z) eL ec (.var 3) (.var 4) (.var 5) ec
  rw [eL, eU] at h
  rw [seed, GateExpr.eval, eL, ite_eq_right (show ¬(Expr.var 0).eval z x < (s.table z).inputs from no)]
  exact h

private theorem get_cells (p : Patch) (z i : Nat) :
    p.startFrame z i 3 = p.cells.eval z (arg i) := rfl

private theorem At.read_seed (a : s.At z i 0 u j) :
    s.seed.eval z (s.square.startFrame z i) =
      Sharing.slot ((s.table z).wire (s.table z).inputs id) (s.table z).height
        (Encoding.Circuit.clip (s.table z).inputs (.var (u % (s.table z).inputs)))
        ((s.table z).base 0 u) j := by
  let x := s.square.startFrame z i
  have ei : x 0 = i := rfl
  have eb : x 4 = s.base.eval z (arg i) := rfl
  have ej : x 5 = s.pos.eval z (arg i) := rfl
  have ec : x 3 = slots (s.table z).height := by
    unfold x
    rw [get_cells s.square z i]
    exact s.eval_cells z i
  have h := seed_slot s z x (Nat.not_lt.mpr a.internal) ec
  rw [ei, eb, ej, a.fields.2.1, a.fields.2.2.1, a.fields.2.2.2] at h
  exact h

theorem At.seed_matches (a : s.At z i 0 u j) :
    s.square.Matches z i ((s.family z).gate i) := by
  have no := Nat.not_lt.mpr a.internal
  have on : 0 < s.square.bypass.eval z (arg i) := by
    rw [eval_early, ite_eq_right no, a.fields.1, ite_eq_left (by decide)]
    exact Nat.zero_lt_one
  have e := Sheet.seed_gate (w := s.W z) (n := s.N z) (m := s.M z) (u := u) (j := j) a.lane a.slot
  exact .direct on (a.read_seed.trans (e.symm.trans (congrArg (s.family z).gate a.addr.symm)))

theorem At.link_leaves (a : s.At z i t u j) :
    s.square.Leaves z i ((s.table z).wire (s.table z).inputs id) ((s.table z).count t)
      (s.link z t u) := by
  intro r _ h b k _
  have e := Twig.eval_compose (lift s.w.wk) (lift s.n.wk) (lift s.m.wk) (lift s.layer)
    (lift s.row) (lift s.col) (.var 2) (.var 3) (.var 4) (.var 5) z
    (frame i 1 r (slots h) b k) (h := h) rfl (Sheet.body (s.W z) (s.N z) (s.M z))
  dsimp only at e
  simp only [eval_lift_frame, eval_closed, a.fields.1, a.coords.1, a.coords.2] at e
  exact e

theorem At.square_matches (a : s.At z i t u j) (ht : 0 < t) (htop : t < s.H z + 3) :
    s.square.Matches z i ((s.family z).gate i) := by
  have on : s.square.bypass.eval z (arg i) = 0 := by
    rw [eval_early, ite_eq_right (Nat.not_lt.mpr a.internal), a.fields.1, ite_eq_right (by omega)]
  have hj : s.square.pos.eval z (arg i) < slots (s.table z).height := by
    change s.pos.eval z (arg i) < _
    rw [a.fields.2.2.1]; exact a.slot
  refine .tree on (s.eval_cells z i) hj a.link_leaves ?_
  rw [eval_len]
  have e := Sheet.gate_at (w := s.W z) (n := s.N z) (m := s.M z) htop a.lane a.slot
  rw [Sheet.body, ite_eq_right (Nat.ne_of_gt ht)] at e
  simp only [square, a.fields.2.2.1, a.fields.2.2.2]
  exact e.symm.trans (congrArg (s.family z).gate a.addr.symm)

theorem square_spec (s : Shape) (z i : Nat) (hi : i < (s.family z).size) :
    s.square.Matches z i ((s.family z).gate i) := by
  by_cases hp : i < (s.table z).inputs
  · have e : (s.family z).gate i = .inp i := Sheet.input_gate hp
    rw [e]; exact input_matches hp
  obtain ⟨t, u, j, a, ht⟩ := unpack (Nat.le_of_not_lt hp) hi
  cases t with
  | zero => exact a.seed_matches
  | succ t => exact a.square_matches (Nat.succ_pos _) ht

theorem uniform (s : Shape) :
    LogUniform s.square.gen s.family (s.square.exponent s.power) (s.square.budget s.power) :=
  s.square.uniform s.power (fun z => Nat.le_of_lt (s.size z)) s.inputs s.square_spec

#print axioms At.seed_matches
#print axioms At.link_leaves
#print axioms At.square_matches
#print axioms square_spec
#print axioms uniform

end CCV.TreeCursor.Shape
