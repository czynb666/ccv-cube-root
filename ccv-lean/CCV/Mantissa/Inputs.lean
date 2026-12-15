import CCV.Mantissa.Storage

namespace CCV.Mantissa
open Sharing Replay Defect

def pairB (B j : Nat) (l r : Reg) : Build Bus :=
  seqB (alignB B j l.2 l.1) fun a =>
  seqB (alignB B j r.2 r.1) fun c =>
  thetaB (alignWidth B j) B a c

def pairN (B j : Nat) := alignN B j + (alignN B j + thetaN (alignWidth B j) B)

variable {B j W a c d b : Nat} {x y t : Rat} {l r : Reg} {v : Trace} {ρ : Env}

theorem pair_spec (hl : Register v ρ b d B j l x) (hr : Register v ρ b d B j r y) :
    Spec v b (pairB B j l r) (pairN B j) (fun o => Code v ρ (b+pairN B j) (d+weightsD B j) B o
      (Series.encode B (quant B (theta (1/2) x y)))) := by
  unfold pairB pairN weightsD
  rw [← Nat.add_assoc b, ← Nat.add_assoc (b+alignN B j), ← Nat.add_assoc d]
  refine Spec.seq hl.align_spec ?_
  intro u hu
  refine Spec.seq (hr.mono (Nat.le_add_right _ _) (Nat.le_refl _)).align_spec ?_
  intro z hz
  exact half_spec (hu.mono (Nat.le_add_right _ _) (Nat.le_refl _)) hz

theorem compile_pair {D : Dag} {xs : List Bool} (hl : RegAt D xs d B j l x)
    (hr : RegAt D xs d B j r y) :
    let p := pairB B j l r
    Built D p (pairN B j) ∧ CodeAt (compile D p) xs (d+weightsD B j) B (p D.size).out
      (Series.encode B (quant B (theta (1/2) x y))) := by
  let p := pairB B j l r
  have e := pair_spec (hl.extend (p D.size)) (hr.extend (p D.size))
  obtain ⟨hn,hs,hg,h⟩ := compile_spec (d := D) (x := xs) (p := p) e
  exact ⟨⟨hn,hs,hg⟩,h.read (Nat.le_of_eq hn.symm)⟩

def regWidth (B j : Nat) := B + expWidth j

/-- Two consecutive registers, with independent run-time exponent inputs. -/
def halfInputsB (B j : Nat) := pairB B j (pins B) (pinsAt B (regWidth B j))

theorem half_inputs (hx : Stored B j x) (hy : Stored B j y) :
    let w := regWidth B j
    let p := halfInputsB B j
    let xs := serialize B j x ++ serialize B j y
    Built (inputsDag (w+w)) p (pairN B j) ∧
      CodeAt (fromInputs (w+w) p) xs (weightsD B j) B (p (w+w)).out
        (Series.encode B (quant B (theta (1/2) x y))) := by
  let w := regWidth B j
  let xs := serialize B j x ++ serialize B j y
  have lw : B + expWidth j = w := rfl
  have hl := load_register [] (serialize B j y) (o := 0) rfl (base := w+w)
    (xs := xs) (B := B) (j := j) (by omega) rfl hx
  have hr := load_register (serialize B j x) [] (o := w) (serialize_length B j x) (base := w+w)
    (xs := xs) (B := B) (j := j) (by omega) (by simp [xs]) hy
  have e := compile_pair hl hr
  rw [Nat.zero_add] at e
  exact e

theorem CodeAt.decode {D : Dag} {xs : List Bool} {u : Bus}
    (hc : CodeAt D xs d B u (Series.encode B x)) (hg : Series.Grid B x) :
    (busValue D xs B u : Rat) / (2 : Rat)^B = x := by
  rw [← Rat.intCast_natCast, hc.2]
  exact hg.decode_encode

theorem half_value (hx : Stored B j x) (hy : Stored B j y) :
    let n := regWidth B j + regWidth B j
    let p := halfInputsB B j
    let xs := serialize B j x ++ serialize B j y
    (busValue (fromInputs n p) xs B (p n).out : Rat) / (2 : Rat)^B =
      quant B (theta (1/2) x y) :=
  (half_inputs hx hy).2.decode (quant_den_dvd _ _)

/-- One register, one numerator and one denominator. No arithmetic inputs are
    used by the builder to choose its gates or addresses. -/
def fractionB (B j W : Nat) : Build Reg :=
  let w := regWidth B j
  updateB B W j (pins B).1 (field w) (field (w+W)) (pins B).2

def fractionInput (B j W : Nat) (x : Rat) (a c : Nat) :=
  serialize B j x ++ word W a ++ word W c

theorem fraction_length (B j W : Nat) (x : Rat) (a c : Nat) :
    (fractionInput B j W x a c).length = regWidth B j+W+W := by
  simp only [fractionInput,List.length_append,serialize_length,length_word,regWidth]

theorem fraction_inputs (hx : Stored B j x) (ha : a < 2^W) (hc : c < 2^W) (ht : Factor a c t) :
    let n := regWidth B j+W+W
    let p := fractionB B j W
    Built (inputsDag n) p (updateN B W j) ∧
      RegAt (fromInputs n p) (fractionInput B j W x a c) (updateD B W j) B (j+1)
        (p n).out (truncSig B (x*t)) := by
  let w := regWidth B j
  let n := w+W+W
  let xs := fractionInput B j W x a c
  have lw : B + expWidth j = w := rfl
  have l := load_register [] (word W a ++ word W c) (o := 0) rfl (base := n)
    (xs := xs) (B := B) (j := j) (by unfold n; omega) (by simp [xs,fractionInput]) hx
  obtain ⟨ua,ea⟩ := read_field (serialize B j x) (word W c) (o := w) (serialize_length B j x)
    (base := n) (xs := xs) (Nat.le_add_right (w+W) W) rfl ha
  obtain ⟨uc,ec⟩ := read_field (serialize B j x ++ word W a) [] (o := w+W)
    (by simp [serialize_length,w,regWidth]) (base := n) (xs := xs) (Nat.le_refl n)
    (by simp [xs,fractionInput]) hc
  have f : Factor (busValue (inputsDag n) xs W (field w))
      (busValue (inputsDag n) xs W (field (w+W))) t := by rw [ea,ec]; exact ht
  have e := compile_step l.2.2.precision l ua uc f
  rw [Nat.zero_add] at e
  exact e

theorem fraction_value (hx : Stored B j x) (ha : a < 2^W) (hc : c < 2^W) (ht : Factor a c t) :
    let n := regWidth B j+W+W
    let p := fractionB B j W
    let D := fromInputs n p
    let xs := fractionInput B j W x a c
    let out := (p n).out
    (busValue D xs (expWidth (j+1)) out.2, busValue D xs B out.1) =
      pack B (j+1) (truncSig B (x*t)) :=
  (fraction_inputs hx ha hc ht).2.canonical

#print axioms compile_pair
#print axioms half_inputs
#print axioms half_value
#print axioms fraction_inputs
#print axioms fraction_value

end CCV.Mantissa
