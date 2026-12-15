import CCV.MixedProbe.Read
import CCV.MixedProbe.Dictionary
import CCV.MixedProbe.Panel
import CCV.MixedProbe.Route
import CCV.MixedProbe.Budget

namespace CCV.MixedProbe

open Words Sharing MixedInput Encoding.Extra.Mixed

variable {m n k : Nat} {b : Data m n (k+1)} {ρ : Env} {x y : Fin (k+1)} {f : Test k}

/-- Every argument to `lookup` is a fixed selector branch label. -/
def localBit (m : Nat) (x y : Fin (k+1)) (f : Test k) (r : Fin n) (j : Fin 17) : Expr :=
  readWords m n r x y fun a s t =>
  fields m n (k+1) r fun c z p q => .lit (lookup x y f j a s t c z p q)

theorem localBit_eval (h : Connected b ρ) (hb : ok b = true) (hf : Locality x y f)
    (r : Fin n) (j : Fin 17) :
    (localBit m x y f r j).eval ρ = f (chunk b r)[j.val]? := by
  rw [localBit, readWords_eval h.raw r, fields_eval h r, Expr.eval, lookup_eq hf hb]

theorem localBit_depth (m : Nat) (x y : Fin (k+1)) (f : Test k) (r : Fin n) (j : Fin 17) :
    (localBit m x y f r j).depth ≤ 0 + (10 * numBits n + 16) + (14 * size m n (k+1) + 14) := by
  apply readWords_depth
  intro a s t
  exact fields_depth _ _ _ _ (fun _ _ _ _ => Nat.le_refl 0)

/-- `i` is a static query, not an address supplied by the input. An empty
    tape needs only the vacant-row literal regardless of the atom count. -/
def formula (m n i : Nat) (x y : Fin (k+1)) (f : Test k) : Expr :=
  if n = 0 then .lit (f none)
  else route m n (k+1) i (f none) (localBit m x y f)

theorem formula_eval (h : Connected b ρ) (hb : ok b = true) (hf : Locality x y f) (i : Nat) :
    (formula m n i x y f).eval ρ = f (assembled b)[i]? := by
  rw [formula]
  split
  · subst n
    simp [Expr.eval, assembled]
  · exact route_eval h hb i f (localBit_eval h hb hf)

theorem formula_depth (m n i : Nat) (x y : Fin (k+1)) (f : Test k) :
    (formula m n i x y f).depth ≤ height m n (k+1) := by
  rw [formula]
  split
  · exact Nat.zero_le _
  next hn => exact Nat.le_trans (route_depth (localBit_depth m x y f)) (room m (k+1) hn)

#print axioms localBit_eval
#print axioms formula_eval
#print axioms formula_depth

end CCV.MixedProbe
