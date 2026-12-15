import CCV.MixedOut.Base
import CCV.SeriesDag.Decode

namespace CCV.MixedOut

open MixedSchedule Sharing Words Model

variable {n z d s t : Nat} {v : Trace} {ρ : Env} {b c : Bool}
  {f : Readout.Tests n Bool} {r : Readout.Tests n Nat}

/-- The same local numbering for wire addresses and their Boolean values.
    Even unused indices point to an old wire. -/
private def pins {α : Type} (s t : α) (r : Readout.Tests n α) : Nat → α
  | 0 => s
  | 1 => t
  | 2 => r.bit
  | i+3 => if h : i < n then r.p ⟨i,h⟩ else if h : i-n < n then r.q ⟨i-n,h⟩ else s

private theorem pins_bit (hs : Bit v ρ z d s (.lit b)) (ht : Bit v ρ z d t (.lit c))
    (hr : TestWires v ρ z d f r) (i : Nat) :
    Bit v (pins b c f) z d (pins s t r i) (.var i) := by
  have h : Bit v ρ z d (pins s t r i) (.lit (pins b c f i)) := by
    match i with
    | 0 => exact hs
    | 1 => exact ht
    | 2 => exact hr.bit
    | j+3 =>
      simp only [pins]
      split
      · exact hr.p _
      split
      · exact hr.q _
      · exact hs
  exact ⟨h.lt, h.eval, h.depth⟩

private def vars (n : Nat) : Readout.Tests n Expr :=
  ⟨.var 2, fun i => .var (i.val+3), fun i => .var (n+i.val+3)⟩

private theorem vars_eval (b c : Bool) (f : Readout.Tests n Bool) :
    (vars n).eval (pins b c f) = f := by
  have p (i : Fin n) : pins b c f (i.val+3) = f.p i := by
    rw [pins, dite_eq_left i.isLt]
  have q (i : Fin n) : pins b c f (n+i.val+3) = f.q i := by
    rw [pins, dite_eq_right (by omega : ¬ n+i.val < n), Nat.add_sub_cancel_left,
      dite_eq_left i.isLt]
  simp only [Readout.Tests.eval, vars, Expr.eval, p, q]
  rfl

private def tag : Option Kind → Expr
  | none => .not (.or (.var 0) (.var 1))
  | some .bit => .var 0
  | some .plane => .and (.not (.var 0)) (.var 1)

private def payload : Option (Val n) → Expr
  | none => tag none
  | some u => .and (tag (some u.kind)) (Readout.line (vars n) u.kind u)

private theorem tag_eval (b c : Bool) (f : Readout.Tests n Bool) (k : Option Kind) :
    (tag k).eval (pins b c f) = true ↔ kindOf b c = k := by
  rcases k with _ | (_ | _) <;> cases b <;> cases c <;> simp [tag, Expr.eval, pins, kindOf]

private theorem payload_eval (b c : Bool) (f : Readout.Tests n Bool) (w : Option (Val n)) :
    (payload w).eval (pins b c f) = true ↔ (kindOf b c).map (Readout.select f) = w := by
  cases w with
  | none =>
    rw [payload, tag_eval]
    cases kindOf b c <;> simp
  | some u =>
    rw [payload, Expr.eval, Bool.and_eq_true, tag_eval, Readout.line_eval, vars_eval]
    cases kindOf b c with
    | none => simp
    | some k =>
      simp only [Option.some.injEq, Option.map]
      constructor
      · rintro ⟨rfl, h⟩; exact h
      · intro h
        have e : k = u.kind := by rw [← h]; cases k <;> rfl
        exact ⟨e, by rw [← e]; exact h⟩

private theorem tag_depth (k : Option Kind) : (tag k).depth ≤ 2 := by
  rcases k with _ | (_ | _) <;> decide

private theorem payload_depth (w : Option (Val n)) : (payload w).depth ≤ rowH n := by
  cases w with
  | none => exact Nat.le_trans (tag_depth none) (by unfold rowH; omega)
  | some u =>
    have h : (vars n).bounded 0 := ⟨Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
    have := Readout.line_depth h u.kind u
    have := tag_depth (some u.kind)
    rw [payload, Expr.depth, rowH]
    omega

/-- Column zero doubles as both absence indicators. -/
private def body (n : Nat) : Nat → Expr
  | 0 => tag none
  | 1 => tag (some .bit)
  | 2 => tag (some .plane)
  | 3 => payload (n := n) (some (.bit false))
  | 4 => payload (n := n) (some (.bit true))
  | 5 => payload (n := n) (some (.plane .bot))
  | 6 => payload (n := n) (some (.plane .top))
  | i+7 => if h : i < n then payload (some (.plane (.atom ⟨i,h⟩))) else .lit false

private theorem body_depth (n : Nat) : Shallow (n+7) (body n) (rowH n) := by
  intro i hi
  have ht (k : Option Kind) := Nat.le_trans (tag_depth k) (show 2 ≤ rowH n by unfold rowH; omega)
  rw [body.eq_def]
  split
  · exact ht _
  · exact ht _
  · exact ht _
  · exact payload_depth _
  · exact payload_depth _
  · exact payload_depth _
  · exact payload_depth _
  · rw [dite_eq_left (by omega)]
    exact payload_depth _

private def kindIx (n : Nat) : Option Kind → Fin (n+7)
  | none => ⟨0, by omega⟩
  | some .bit => ⟨1, by omega⟩
  | some .plane => ⟨2, by omega⟩

private def valueIx : Option (Val n) → Fin (n+7)
  | none => kindIx n none
  | some (.bit false) => ⟨3, by omega⟩
  | some (.bit true) => ⟨4, by omega⟩
  | some (.plane .bot) => ⟨5, by omega⟩
  | some (.plane .top) => ⟨6, by omega⟩
  | some (.plane (.atom i)) => ⟨i.val+7, by omega⟩

private theorem body_kind (n : Nat) (k : Option Kind) : body n (kindIx n k) = tag k := by
  rcases k with _ | (_ | _) <;> rfl

private theorem body_value (w : Option (Val n)) : body n (valueIx w) = payload w := by
  rcases w with _ | ((_ | _) | (_ | i | _)) <;> try rfl
  change body n (i.val+7) = _
  rw [body, dite_eq_left i.isLt]

def decodeB (s t : Nat) (r : Readout.Tests n Nat) : Build (Ports n) :=
  seqB (patches (n+7) (rowH n) (body n) (pins s t r)) fun a =>
    pureB ⟨fun k => a (kindIx n k), fun w => a (valueIx w)⟩

theorem decode_size (s t : Nat) (r : Readout.Tests n Nat) (z : Nat) :
    (decodeB s t r z).size = rowN n := rfl

theorem decode_none (s t : Nat) (r : Readout.Tests n Nat) (z : Nat) :
    (decodeB s t r z).out.kind none = (decodeB s t r z).out.value none := rfl

theorem decode_spec (hs : Bit v ρ z d s (.lit b)) (ht : Bit v ρ z d t (.lit c))
    (hr : TestWires v ρ z d f r) :
    Spec v z (decodeB s t r) (rowN n) (PortWires v ρ (z+rowN n) (d+rowD n)
      ((kindOf b c).map (Readout.select f))) := by
  rw [rowD, ← Nat.add_assoc d]
  refine Spec.seq (m := 0) (patches_spec (fun i _ =>
    SeriesDag.Layout.models (pins_bit hs ht hr) (body n i)) (body_depth n)) ?_
  intro a ha
  apply Spec.pure
  have lane (i : Fin (n+7)) {p : Prop} [Decidable p]
      (he : (body n i).eval (pins b c f) = true ↔ p) :
      Bit v ρ (z+rowN n) (d+rowH n+1) (a i) (.lit (decide p)) := by
    have h := ha i i.isLt
    refine ⟨h.lt, h.eval.trans ?_, h.depth⟩
    apply Bool.eq_iff_iff.mpr
    rwa [Expr.eval, decide_eq_true_eq]
  constructor
  · intro k
    apply lane (kindIx n k)
    rw [body_kind, tag_eval]
    rcases kindOf b c with _ | (_ | _) <;> rfl
  · intro w
    apply lane (valueIx w)
    rw [body_value, payload_eval]

#print axioms decode_size
#print axioms decode_none
#print axioms decode_spec

end CCV.MixedOut
