import CCV.Lift.Block

namespace CCV.Congruence

open CCV.Lift

variable {l : Lang} {V : Type} (A : Alg l V) (v : Nat → Option V)
    {ρ : Nat → Option Nat} {rs : List (Row l)}

/-- The local list is computed from one template and the external data `v`.
    Port references emit no entries. -/
def post : Expr l → List (Option V)
  | .port _ => []
  | .src a => [some (A.src a)]
  | .un a e => post e ++ [(Expr.un a e).eval A v]
  | .bin a e f => post e ++ post f ++ [(Expr.bin a e f).eval A v]

def postBlock (b : Block l) := b.1.elim [] (post A v) ++ b.2.elim [] (post A v)

theorem post_length (e : Expr l) : (post A v e).length = e.size := by
  induction e <;> simp [post, Expr.size, *, Nat.add_assoc]

theorem postBlock_length (b : Block l) : (postBlock A v b).length = b.size := by
  rcases b with ⟨_ | e, _ | f⟩ <;> simp [postBlock, Block.size, post_length]

theorem values_post (e : Expr l) (hp : Inputs A ρ rs v e.refs) :
    values A (e.flatten ρ rs).1 = values A rs ++ post A v e := by
  induction e generalizing rs with
  | port p => simp [Expr.flatten, post]
  | src a => exact values_snoc A rs (.src a)
  | un a e ih =>
    simp only [Expr.flatten, post, values_snoc, Row.eval, Expr.eval, ih hp,
      e.flatten_read ρ rs A v hp, List.append_assoc]
  | bin a e f ih ik =>
    have he : Inputs A ρ rs v e.refs := fun p h => hp p (List.mem_append.mpr (.inl h))
    have hf : Inputs A ρ rs v f.refs := fun p h => hp p (List.mem_append.mpr (.inr h))
    have hv := hf.extend (e.flatten_prefix ρ rs)
    have hb := e.flatten_lt ρ rs (fun p h => by
      obtain ⟨i, hi, lt, _⟩ := he p h; exact ⟨i, hi, lt⟩)
    simp only [Expr.flatten, post, values_snoc, Row.eval, Expr.eval, ik hv, ih he,
      f.flatten_old ρ _ A hb, f.flatten_read ρ _ A v hv, e.flatten_read ρ rs A v he,
      List.append_assoc]

private theorem values_one (e : Option (Expr l))
    (hp : Inputs A ρ rs v (e.elim [] Expr.refs)) :
    values A (appendOne e ρ rs).1 = values A rs ++ e.elim [] (post A v) := by
  cases e with
  | none => simp [appendOne]
  | some e => exact values_post A v e hp

theorem values_postBlock (b : Block l) (hp : Inputs A ρ rs v b.refs) :
    values A (b.flatten ρ rs).1 = values A rs ++ postBlock A v b := by
  have hl : Inputs A ρ rs v (b.1.elim [] Expr.refs) :=
    fun p h => hp p (List.mem_append.mpr (.inl h))
  have hr : Inputs A ρ rs v (b.2.elim [] Expr.refs) :=
    fun p h => hp p (List.mem_append.mpr (.inr h))
  rw [Block.flatten, values_one A v b.2 (hr.extend (appendOne_prefix b.1 ρ rs)),
    values_one A v b.1 hl, List.append_assoc]
  rfl

#print axioms postBlock_length
#print axioms values_postBlock

end CCV.Congruence
