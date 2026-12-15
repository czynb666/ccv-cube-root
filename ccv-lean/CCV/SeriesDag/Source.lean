import CCV.SeriesDag.Base
import CCV.SeriesDag.SourceRows
import CCV.BooleanValue

namespace CCV.SeriesDag
open Sharing Series

variable {base b : Nat} {gs : List Model.BGate} {v : Trace} {ρ : Env}

namespace Source

/-- Slot `i+2` complements the original input at address `i`, not a row
    result. Repeated loads of either polarity share that address. -/
def gate : Nat → Replay.Gate
  | 0 => .lit false
  | 1 => .lit true
  | i+2 => .bin .nand i i

/-- The two truth-table entries of a mask on an external source determine
    whether its wire is a literal, the input itself, or its complement. -/
def select (b : Nat) (i : Fin base) : Bool → Bool → Nat
  | false, false => b
  | false, true => b + (i.val+2)
  | true, false => i.val
  | true, true => b+1

def address (b : Nat) (f : Row → Bool) : Lift.Row (lang base) → Nat
  | .src (.inr i) => select b i (f .plus) (f .minus)
  | .src (.inl c) => b + (f (if c then .plus else .minus)).toNat
  | .un _ a => b + (f (.inv a)).toNat
  | .bin _ a c => b + (f (.avg a c)).toNat

def pin (b : Nat) (rs : List (Lift.Row (lang base))) (i : Nat) (f : Row → Bool) : Nat :=
  match rs[i]? with
  | some r => address b f r
  | none => b + (f .minus).toNat

def pins (b : Nat) (rs : List (Lift.Row (lang base))) : Pins where
  plus i := pin b rs i isPlus
  minus i := pin b rs i isMinus
  inv i j := pin b rs i (fun r => isInv r j)
  lhs i j := pin b rs i (fun r => isLhs r j)
  rhs i j := pin b rs i (fun r => isRhs r j)

private structure Signals (v : Trace) (ρ : Env) (base b : Nat) : Prop where
  lit : ∀ c : Bool, Bit v ρ (b+(base+2)) 1 (b+c.toNat) (.lit c)
  pos : ∀ i : Fin base, Bit v ρ (b+(base+2)) 1 i.val (.lit (ρ i))
  neg : ∀ i : Fin base, Bit v ρ (b+(base+2)) 1 (b+(i.val+2)) (.lit (!ρ i))

private theorem signals (hx : Rep v ρ base 0 base id Words.Expr.var) (hb : base ≤ b)
    (e : ∀ j, j < base+2 → Eqn v (b+j) (gate j)) : Signals v ρ base b := by
  constructor
  · intro c
    have hc : c.toNat < base+2 := by cases c <;> simp <;> omega
    obtain ⟨he,hd⟩ := e c.toNat hc
    refine ⟨Nat.add_lt_add_left hc b, ?_, ?_⟩
    · cases c <;> exact he
    · cases c <;> rw [hd] <;> exact Nat.zero_le _
  · intro i
    have hi := hx i i.isLt
    exact ⟨Nat.lt_of_lt_of_le i.isLt (Nat.le_trans hb (Nat.le_add_right _ _)),
      hi.eval, Nat.le_trans hi.depth (Nat.zero_le _)⟩
  · intro i
    have hv : v.val i = ρ i := (hx i i.isLt).eval
    have hd : v.dep i ≤ 0 := (hx i i.isLt).depth
    obtain ⟨he,ht⟩ := e (i.val+2) (by omega)
    change v.val (b+(i.val+2)) = !(v.val i && v.val i) at he
    change v.dep (b+(i.val+2)) = max (v.dep i) (v.dep i) + 1 at ht
    rw [hv, Bool.and_self] at he
    exact ⟨by omega, he, by omega⟩

private theorem Signals.depth (h : Signals v ρ base b) (j : Nat) (hj : j < base+2) :
    v.dep (b+j) ≤ 1 := by
  match j with
  | 0 => exact (h.lit false).depth
  | 1 => exact (h.lit true).depth
  | i+2 => exact (h.neg ⟨i, Nat.lt_of_add_lt_add_right hj⟩).depth

private theorem Signals.select_bit (h : Signals v ρ base b) (i : Fin base) (p n : Bool) :
    Bit v ρ (b+(base+2)) 1 (select b i p n) (.lit (if ρ i then p else n)) := by
  cases p <;> cases n
  · rw [ite_self]; exact h.lit false
  · rw [show (if ρ i then false else true) = (!ρ i) by cases ρ i <;> rfl]
    exact h.neg i
  · rw [show (if ρ i then true else false) = ρ i by cases ρ i <;> rfl]
    exact h.pos i
  · rw [ite_self]; exact h.lit true

private theorem Signals.address_bit (h : Signals v ρ base b) (f : Row → Bool)
    (r : Lift.Row (lang base)) :
    Bit v ρ (b+(base+2)) 1 (address b f r)
      (.lit (f (importRow (BooleanValue.translated (realize ρ r)).shape))) := by
  cases r with
  | src s =>
    change Bool ⊕ Fin base at s
    cases s with
    | inl c => cases c <;> exact h.lit _
    | inr i =>
      have hi := h.select_bit i (f .plus) (f .minus)
      change Bit _ _ _ _ _ (.lit (f (importRow (Defect.Gate.src (ρ i)).shape)))
      cases e : ρ i <;> rw [e] at hi <;> exact hi
  | un | bin => exact h.lit _

private theorem Signals.knows (h : Signals v ρ base b) (rs : List (Lift.Row (lang base)))
    (m : Nat) : Knows v ρ (b+(base+2)) 1 m (pins b rs)
      (layout (BooleanValue.circuit (rs.map (realize ρ)))) := by
  have bit (i : Nat) (f : Row → Bool) : Bit v ρ (b+(base+2)) 1 (pin b rs i f)
      (.lit (f (layout (BooleanValue.circuit (rs.map (realize ρ))) i))) := by
    simp only [pin, layout, importRows, Defect.shapes, BooleanValue.circuit, List.getElem?_map]
    cases rs[i]? with
    | none => exact h.lit (f .minus)
    | some r => exact h.address_bit f r
  exact ⟨fun i _ => bit i isPlus, fun i _ => bit i isMinus,
    fun i _ j _ => bit i (fun r => isInv r j), fun i _ j _ => bit i (fun r => isLhs r j),
    fun i _ j _ => bit i (fun r => isRhs r j)⟩

end Source

def sourceN (base : Nat) (_gs : List Model.BGate) := base+2
def sourceD (_base : Nat) (_gs : List Model.BGate) := 1

def sourceB (base : Nat) (gs : List Model.BGate) : Build Pins := fun b =>
  ⟨base+2, Source.gate, Source.pins b (Source.rows base gs)⟩

theorem source_size (base b : Nat) (gs : List Model.BGate) :
    (sourceB base gs b).size = sourceN base gs := rfl

theorem source_safe (base b : Nat) (gs : List Model.BGate) : Safe b (sourceB base gs b) := by
  intro j _
  match j with
  | 0 | 1 => trivial
  | i+2 => exact And.intro (by omega : i < b+(i+2)) (by omega : i < b+(i+2))

private theorem source_of_rows (hx : Rep v ρ base 0 base id Words.Expr.var) (hb : base ≤ b)
    (hr : (Source.rows base gs).map (Source.realize ρ) = (Lift.Scalar.net ρ gs).rows) :
    Spec v b (sourceB base gs) (sourceN base gs) (fun p =>
      Knows v ρ (b+sourceN base gs) (sourceD base gs) (Lift.Scalar.net ρ gs).rows.length p
        (layout (BooleanValue.circuit (Lift.Scalar.net ρ gs).rows))) := by
  intro e
  have hs := source_safe base b gs
  have h := Source.signals hx hb (fun j hj => e j hj hj (hs j hj))
  refine ⟨rfl, hs, ?_⟩
  rw [← hr]
  exact h.knows _ _

theorem source_spec (hx : Rep v ρ base 0 base id Words.Expr.var) (hb : base ≤ b)
    (hg : Encoding.Inputs base gs) :
    Spec v b (sourceB base gs) (sourceN base gs) (fun p =>
      Knows v ρ (b+sourceN base gs) (sourceD base gs) (Lift.Scalar.net ρ gs).rows.length p
        (layout (BooleanValue.circuit (Lift.Scalar.net ρ gs).rows))) :=
  source_of_rows hx hb (Source.realize_inputs hg ρ)

/-- A zero-extended tape needs no range hypothesis on the syntax. -/
theorem source_spec_bits {xs : List Bool} (hx : Rep v (inputEnv xs) base 0 base id Words.Expr.var)
    (hb : base ≤ b) (hlen : xs.length ≤ base) (gs : List Model.BGate) :
    let a := Lift.Scalar.net (inputEnv xs) gs
    Spec v b (sourceB base gs) (sourceN base gs) (fun p =>
      Knows v (inputEnv xs) (b+sourceN base gs) (sourceD base gs) a.rows.length p
        (layout (BooleanValue.circuit a.rows))) := by
  apply source_of_rows hx hb
  apply Source.realize_rows
  intro _ i _ hi
  simp [inputEnv, List.getElem?_eq_none (Nat.le_trans hlen hi)]

/-- The standalone DAG also bounds the depth of gates unused by the row masks. -/
theorem compile_source {xs : List Bool} (hlen : xs.length ≤ base) (gs : List Model.BGate) :
    let a := Lift.Scalar.net (inputEnv xs) gs
    let p := sourceB base gs
    let C := fromInputs base p
    Mantissa.Built (inputsDag base) p (sourceN base gs) ∧
      (∀ i, i < C.size → C.depth i ≤ sourceD base gs) ∧
      Knows (dagTrace C xs) (inputEnv xs) C.size (sourceD base gs) a.rows.length (p base).out
        (layout (BooleanValue.circuit a.rows)) := by
  let p := sourceB base gs
  have hx := inputs_rep base p xs
  obtain ⟨hn,hs,hg,hk⟩ := compile_spec (d := inputsDag base) (p := p) (x := xs)
    (source_spec_bits hx (Nat.le_refl base) hlen gs)
  refine ⟨⟨hn,hs,hg⟩, ?_, hk⟩
  intro i hi
  by_cases h : i < base
  · exact Nat.le_trans (hx i h).depth (Nat.zero_le _)
  · have he := extend_exec (inputsDag base) (p base) xs
    have sig := Source.signals hx (Nat.le_refl base) (fun j hj => he j hj (hs j hj))
    change i < base+(base+2) at hi
    have hd := sig.depth (i-base) (by omega)
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt h)] at hd
    exact hd

#print axioms source_size
#print axioms source_safe
#print axioms source_spec
#print axioms source_spec_bits
#print axioms compile_source

end CCV.SeriesDag
