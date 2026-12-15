import CCV.Lift.BooleanNet
import CCV.Encoding.Catalog

namespace CCV.SeriesDag.Source
open Model Lift

/-- Preserve the external address until the row is wired. The ordinary
    flattener still allocates all rows, including the comparator's sources. -/
def lang (base : Nat) : Lang := ⟨Bool ⊕ Fin base, Unit, Unit⟩

variable {base : Nat} {gs : List BGate} {ρ : Nat → Bool}

private def fixed : Expr Scalar.lang → Expr (lang base)
  | .port p => .port p
  | .src c => .src (.inl c)
  | .un u x => .un u (fixed x)
  | .bin u x y => .bin u (fixed x) (fixed y)

private def block (base : Nat) : BGate → Block (lang base)
  | .input i => (some (.src (if h : i < base then .inr ⟨i,h⟩ else .inl false)), none)
  | g =>
    let t := Scalar.emit (fun _ => false) g
    (t.1.map fixed, t.2.map fixed)

def rows (base : Nat) (gs : List BGate) : List (Row (lang base)) :=
  (compile BGate.refs (block base) gs).rows

def realize (ρ : Nat → Bool) : Row (lang base) → Row Scalar.lang
  | .src (.inl c) => .src c
  | .src (.inr i) => .src (ρ i)
  | .un u a => .un u a
  | .bin u a b => .bin u a b

private def MatchesNet (ρ : Nat → Bool) (a : Net (lang base)) (c : Net Scalar.lang) : Prop :=
  a.rows.map (realize ρ) = c.rows ∧ a.ports = c.ports

private theorem MatchesNet.append {a : Net (lang base)} {c : Net Scalar.lang}
    (h : MatchesNet ρ a c) (g : BGate) (hg : ∀ i, g = .input i → base ≤ i → ρ i = false) :
    MatchesNet ρ (a.append g.refs (block base g)) (c.append g.refs (Scalar.emit ρ g)) := by
  have hl : a.rows.length = c.rows.length := by
    simpa only [List.length_map] using congrArg List.length h.1
  cases g with
  | input i =>
    by_cases hi : i < base
    · simp [MatchesNet, Net.append, block, Scalar.emit, Block.flatten, appendOne,
        Expr.flatten, realize, hi, h.1, h.2, hl]
    · simp [MatchesNet, Net.append, block, Scalar.emit, Block.flatten, appendOne,
        Expr.flatten, realize, hi, h.1, h.2, hl, hg i rfl (Nat.le_of_not_lt hi)]
  | _ => simp [MatchesNet, Net.append, block, Scalar.emit, Scalar.meetExpr, Scalar.joinExpr,
      fixed, Block.flatten, appendOne, Expr.flatten, realize, h.1, h.2, hl]

private theorem extend {a : Net (lang base)} {c : Net Scalar.lang} (h : MatchesNet ρ a c)
    (hg : ∀ (k i : Nat), gs[k]? = some (BGate.input i) → base ≤ i → ρ i = false) :
    MatchesNet ρ (extendNet BGate.refs (block base) a gs)
      (extendNet BGate.refs (Scalar.emit ρ) c gs) := by
  induction gs generalizing a c with
  | nil => exact h
  | cons g gs ih =>
    apply ih (h.append g (fun i e => hg 0 i (congrArg some e)))
    exact fun k i e => hg (k+1) i e

/-- The compatibility premise also allows unbounded indices on a zero-extended tape. -/
theorem realize_rows (hg : ∀ (k i : Nat), gs[k]? = some (BGate.input i) → base ≤ i → ρ i = false) :
    (rows base gs).map (realize ρ) = (Scalar.net ρ gs).rows :=
  (extend (a := Net.empty) (c := Net.empty) ⟨rfl,rfl⟩ hg).1

theorem realize_inputs (hg : Encoding.Inputs base gs) (ρ : Nat → Bool) :
    (rows base gs).map (realize ρ) = (Scalar.net ρ gs).rows :=
  realize_rows fun k i e hi => False.elim (Nat.not_lt.mpr hi (hg k i e))

#print axioms realize_rows
#print axioms realize_inputs

end CCV.SeriesDag.Source
