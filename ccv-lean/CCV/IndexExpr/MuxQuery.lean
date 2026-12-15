import CCV.IndexExpr.MuxGates
import CCV.IndexExpr.Generator

namespace CCV.IndexExpr.Mux
open Registers Replay RowLayout SeriesDag

variable {w n m cap p i j : Nat}

/-- Input gates, plus the left subtree and the root of every output patch. -/
def Known (w n m cap i : Nat) : Prop :=
  i < inputs w n m ∨ (startAt w n m cap ≤ i ∧
    Outer (span n) ((i - startAt w n m cap) % span n))

theorem known_lane (w m cap p : Nat) (hj : j < span n) (ho : Outer (span n) j) :
    Known w n m cap (gateNo w n m cap p j) := by
  right
  rw [gateNo, Nat.add_assoc, Nat.add_sub_cancel_left, (Sharing.lane_unpack p hj).2]
  exact ⟨Nat.le_add_right .., ho⟩

theorem known_value (w n m cap p : Nat) : Known w n m cap (Encoded.valuePin w n m cap p) := by
  have h : 0 < span n := Sharing.slots_pos _
  exact known_lane w m cap p (show span n - 1 < span n by omega) (.inr rfl)

private def branch (S src i j : Expr 1) (rest : GateExpr 1) : GateExpr 1 :=
  .branch j (S/2)
    (.branch j (S/2 - 1) (.lit false) (.bin .and src src))
    (.branch j (S-1) rest (.bin .and (i-S/2-1) (i-1)))

/-- `rest` is in the original environment, including the original ID. -/
def plug (w n m cap : Expr 1) (rest : GateExpr 1) : GateExpr 1 :=
  let i := Expr.idNo
  let S := (Sizes.mux (11 * Form.ofExpr n)).slots.term
  let b := ((Sizes.front (.ofExpr w) (.ofExpr n) (.ofExpr m)) +
    Sizes.data (.ofExpr n) (.ofExpr cap)).term
  let p := (i-b)/S
  let j := (i-b)%S
  .branch i (Rows.inputs w n m) (.inp i)
    (.branch i b rest (branch S (Rows.present w n m p) i j rest))

private def lookup (w n m c i : Nat) (rest : Gate) :=
  let S := span n
  let b := startAt w n m c
  let j := (i-b)%S
  let p := (i-b)/S
  if i < inputs w n m then Gate.inp i else if i < b then rest else
    if j < S/2 then
      if j < S/2-1 then Gate.lit false else Gate.bin .and (Encoded.present w n m p) (Encoded.present w n m p)
    else if j < S-1 then rest else Gate.bin .and (i-S/2-1) (i-1)

private theorem eval_plug (w n m c : Expr 1) (rest : GateExpr 1) (z i : Nat) :
    (plug w n m c rest).eval z (arg i) = lookup (w.eval z (arg i)) (n.eval z (arg i))
      (m.eval z (arg i)) (c.eval z (arg i)) i (rest.eval z (arg i)) := by
  let S := (Sizes.mux (11 * Form.ofExpr n)).slots
  let b := (Sizes.front (.ofExpr w) (.ofExpr n) (.ofExpr m)) + Sizes.data (.ofExpr n) (.ofExpr c)
  let p := (Expr.idNo-b.term)/S.term
  let s := arg i
  let j := (i-b.term.eval z s)%S.term.eval z s
  let src := Rows.present w n m p
  change (if i < (Rows.inputs w n m).eval z s then Gate.inp i else
    if i < b.term.eval z s then rest.eval z s else if j < S.term.eval z s/2 then
      if j < S.term.eval z s/2-1 then Gate.lit false else Gate.bin .and (src.eval z s) (src.eval z s)
    else if j < S.term.eval z s-1 then rest.eval z s else
      Gate.bin .and (i-S.term.eval z s/2-1) (i-1)) = _
  have ep : p.eval z s = (i-b.term.eval z s)/S.term.eval z s := rfl
  unfold src j
  rw [Rows.eval_inputs, Rows.eval_present, ep, S.spec, b.spec]
  rfl

private theorem lookup_ok (hi : i < (Encoded.graph w n m cap).size) (g : Gate)
    (hg : ¬ Known w n m cap i → g = (Encoded.graph w n m cap).gate i) :
    lookup w n m cap i g = (Encoded.graph w n m cap).gate i := by
  unfold lookup
  dsimp only
  split
  · next hx => exact (input_gate cap hx).symm
  next hx =>
    split
    · next h =>
      exact hg (fun e => Nat.not_le_of_gt h (e.resolve_left hx).1)
    next h =>
      let b := startAt w n m cap
      let S := span n
      let p := (i-b)/S
      let j := (i-b)%S
      have hs : 0 < S := Sharing.slots_pos _
      have hj : j < S := Nat.mod_lt _ hs
      have hp : p < 2*n := by
        rw [size] at hi
        apply (Nat.div_lt_iff_lt_mul hs).mpr
        change i - b < 2*n*S
        change i < b + 2*n*S at hi
        change ¬ i < b at h
        omega
      have he : gateNo w n m cap p j = i := by
        change b + (i-b)/S*S + (i-b)%S = i
        rw [Nat.add_assoc, Nat.mul_comm, Nat.div_add_mod, Nat.add_sub_of_le (Nat.le_of_not_lt h)]
      have ok (ho : Outer S j) : answer S (Encoded.present w n m p) i j =
          (Encoded.graph w n m cap).gate i := by
        have ha := outer_gate w m cap hp hj ho
        rw [he] at ha
        exact ha.symm
      split
      · next lt =>
        have ha := ok (.inl lt)
        rwa [answer, ite_eq_left lt] at ha
      next ge =>
        split
        · next lt =>
          apply hg
          intro e
          rcases (e.resolve_left hx).2 with a | a
          · exact ge a
          · exact Nat.ne_of_lt lt a
        · next last =>
          change ¬ j < S-1 at last
          have ha := ok (.inr (by omega))
          rwa [answer, ite_eq_right ge] at ha

theorem plug_ok (w n m cap : Expr 1) (rest : GateExpr 1) (z i : Nat) :
    let s := arg i
    let C := Encoded.graph (w.eval z s) (n.eval z s) (m.eval z s) (cap.eval z s)
    i < C.size → (¬ Known (w.eval z s) (n.eval z s) (m.eval z s) (cap.eval z s) i →
      rest.eval z s = C.gate i) → (plug w n m cap rest).eval z s = C.gate i := by
  intro s C hi hr
  rw [eval_plug]
  exact lookup_ok hi _ hr

#print axioms known_value
#print axioms plug_ok

end CCV.IndexExpr.Mux
