import CCV.Encoding.MixedCost
import CCV.RowLayout.Sheet
import CCV.Lift.PlaneNet
import CCV.Lift.PlaneSlots

namespace CCV.MixedInput
open Model Words Sharing Encoding.Extra Encoding.Extra.Mixed

variable {m n N : Nat}

def inputs (m n N : Nat) := m + size m n N * ((N+5)*n)
def short (m n N : Nat) := 32 * size m n N + 96
def wide (m n N : Nat) := 64 * size m n N + 192

def Matches (b : Data m n N) (ρ : Env) : Prop := ∀ j, j < inputs m n N → ρ j = b.env j

def isolate (m n N : Nat) (e : Expr) := Encoding.Circuit.clip (inputs m n N) e

def copyRef (p : Nat) : Gate N → Option Nat
  | .copy q => if p % 2 = 0 then some q else none
  | _ => none

def hop (gs : List (Gate N)) (p : Nat) : Nat :=
  (gs[p / 2]?.bind (copyRef p)).getD p

def directKind (p : Nat) (g : Gate N) : Option Kind :=
  let o := g.outputs (fun _ => none)
  if p % 2 = 0 then o.1 else o.2

abbrev Starts := Nat → Nat → Nat → RowLayout.Table

structure StartLaw (s : Starts) : Prop where
  eval : ∀ {m n N} {b : Data m n N} {ds : Rows n N} {i : Nat}, Reads b ds → i ≤ n →
    ∀ (x : Env) (k : Nat), (s m n N i k).eval b.env = true ↔
      (Lift.Mixed.net x ((List.ofFn ds).take i)).rows.length = k
  depth : ∀ m n N i k, (s m n N i k).depth ≤ short m n N

end CCV.MixedInput
