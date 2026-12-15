import CCV.MixedProbe.Base

namespace CCV.MixedProbe

open MixedInput Encoding.Extra.Mixed

variable {m n k : Nat} {x y : Fin (k+1)} {f : Test k} {b : Data m n (k+1)}

private def twoImages (x y : Fin (k+1)) (s t : Nat) (u : Fin (k+1)) : Fin (k+1) :=
  let v := if u = x then s else if u = y then t else 0
  if h : v < k+1 then ⟨v, h⟩ else 0

private def atGate (f : Test k) (j : Nat) (g : Model.Gate (k+1)) (c : Bool) (z : Nat)
    (p q : Option Nat) : Bool :=
  let port := fun a => if g.refs[0]? = some a then p else q
  f (Local.block port (Lift.Mixed.emit (fun _ => c) g) z)[j]?

/-- Bypass the full-table check in `Record.parse` for permutation rows.
    The representative need not be injective: only its two images matter. -/
def lookup (x y : Fin (k+1)) (f : Test k) (j : Nat) (r : Record (k+1)) (s t : Nat)
    (c : Bool) (z : Nat) (p q : Option Nat) : Bool :=
  let g := if r.tag = 12 then Model.Gate.perm (twoImages x y s t) r.p
    else (blank r).parse.getD .pad
  atGate f j g c z p q

private theorem lookup_code (hf : Locality x y f) (g : Model.Gate (k+1)) (j : Nat)
    (c : Bool) (z : Nat) (p q : Option Nat) :
    lookup x y f j (blank (code g)) ((code g).images x) ((code g).images y) c z p q =
      atGate f j g c z p q := by
  cases g with
  | perm τ a =>
    cases j with
    | zero =>
      refine hf _ (twoImages x y (τ x).val (τ y).val) τ ?_ ?_
      · simp [twoImages]
      · by_cases h : y = x <;> simp [twoImages, h]
    | succ _ => rfl
  | const v => cases v <;> rfl
  | load v => cases v <;> simp [lookup, blank, code, Record.parse]
  | pack _ _ _ _ | split _ _ => simp [lookup, blank, code, Record.parse]
  | _ => rfl

theorem lookup_eq (hf : Locality x y f) (hb : ok b = true) (i : Fin n) (j : Nat) :
    lookup x y f j (blank (record b i)) ((record b i).images x) ((record b i).images y)
      (loadAt n (output b) i) (startAt n (output b) i)
      (operand n (output b) i 0) (operand n (output b) i 1) = f (chunk b i)[j]? := by
  have ports (g : Model.Gate (k+1)) :
      (fun a => if g.refs[0]? = some a then operand n (output b) i 0 else operand n (output b) i 1) =
        localPort n (output b) i g := by
    funext a
    unfold localPort
    split <;> rfl
  rw [((accepted hb).1 i).1, lookup_code hf, atGate, chunk]
  simp only [ports]

#print axioms lookup_eq

end CCV.MixedProbe
