import CCV.RowLayout.AliasSeed

namespace CCV.RowLayout
open Model Sharing Lift.Scalar

variable {gs : List BGate} {g : BGate} {p q i : Nat}

/-- Offset from a record's starting row, only for newly allocated outputs. -/
def aliasOffset (p : Nat) : BGate → Option Nat
  | .input _ | .const _ | .neg _ => if p % 2 = 0 then some 0 else none
  | .cmp .. => some (if p % 2 = 0 then 5 else 10)
  | _ => none

private theorem port_snoc (x : Env) (ys : List BGate) (g : BGate) (hp : p / 2 = ys.length) :
    (net x (ys ++ [g])).ports.out p =
      match copyRef p g with
      | some q => some (((net x ys).ports.out q).getD 0)
      | none => (aliasOffset p g).map ((net x ys).rows.length + ·) := by
  have hl : p = 2 * ys.length ↔ p % 2 = 0 := by omega
  have hr : p = 2 * ys.length + 1 ↔ p % 2 ≠ 0 := by omega
  simp only [net, Lift.compile_snoc, Lift.Net.append, Store.push, Lift.compile_time, hl, hr]
  by_cases he : p % 2 = 0 <;> cases g <;>
    simp [he, copyRef, aliasOffset, Lift.Block.flatten, Lift.appendOne, emit, meetExpr,
      joinExpr, Lift.Expr.flatten]

private theorem port_take (x : Env) (hi : i ≤ gs.length) (hp : p < 2*i) :
    (net x gs).ports.out p = (net x (gs.take i)).ports.out p := by
  have old := (Lift.compile_prefix BGate.refs (emit x) (gs.take i) (gs.drop i)).2
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hi] at old
  exact old p hp

/-- The compiler's fallback `getD 0` is immaterial: a legal reference has a
    real address even after the referenced port has been consumed. -/
private theorem old_address (x : Env) (h : Encoding.Legal gs) (e : gs[i]? = some g)
    (hq : q ∈ g.refs) :
    some (((net x (gs.take i)).ports.out q).getD 0) = (net x gs).ports.out q := by
  have hi := (List.getElem?_eq_some_iff.mp e).1
  rw [← port_take x (Nat.le_of_lt hi) (h.ref_lt e hq)]
  obtain ⟨j, a, ej, _, prod⟩ := (h.1 i g e).2 q hq
  obtain ⟨u, hu⟩ := (Encoding.bRun_iff_legal x gs).mpr h
  obtain ⟨b, hb⟩ := ((Encoding.bRun_shape hu).2.2.2 q).mpr ⟨j, a, ej, prod⟩
  let unitAlg : Lift.Alg lang Unit := ⟨fun _ => (), fun _ _ => (), fun _ _ _ => ()⟩
  have compiled := (template x).realize unitAlg (bRun_iff_trace.mp hu)
  obtain ⟨r, hr, _⟩ := (compiled.port q).address hb
  change (net x gs).ports.out q = some r at hr
  rw [hr, Option.getD_some]

private theorem port_formula (x : Env) (h : Encoding.Legal gs) (e : gs[p / 2]? = some g) :
    (net x gs).ports.out p =
      match copyRef p g with
      | some q => (net x gs).ports.out q
      | none => (aliasOffset p g).map ((net x (gs.take (p / 2))).rows.length + ·) := by
  have hi := (List.getElem?_eq_some_iff.mp e).1
  have hl : p / 2 = (gs.take (p / 2)).length := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  rw [port_take x (i := p / 2 + 1) hi (by omega), List.take_add_one, e,
    Option.toList_some, port_snoc x _ g hl]
  cases hc : copyRef p g with
  | none => rfl
  | some q => exact old_address x h e (copyRef_mem hc)

theorem hop_out (x : Env) (h : Encoding.Legal gs) (p : Nat) :
    (net x gs).ports.out p = (net x gs).ports.out (hop gs p) := by
  cases e : gs[p / 2]? with
  | none => simp [hop, e]
  | some g =>
    rw [hop_row e]
    cases hc : copyRef p g with
    | none => rfl
    | some q => rw [port_formula x h e, hc]; rfl

theorem jump_out (x : Env) (h : Encoding.Legal gs) (k p : Nat) :
    (net x gs).ports.out p = (net x gs).ports.out (jump k (hop gs) p) := by
  induction k generalizing p with
  | zero => exact hop_out x h p
  | succ k ih => exact (ih p).trans (ih _)

theorem fixed_out (x : Env) (h : Encoding.Legal gs) (e : gs[p / 2]? = some g)
    (hf : hop gs p = p) :
    (net x gs).ports.out p = (aliasOffset p g).map ((net x (gs.take (p / 2))).rows.length + ·) := by
  rw [port_formula x h e]
  cases hc : copyRef p g with
  | none => rfl
  | some q =>
    rw [hop_row e, hc, Option.getD_some] at hf
    have := h.ref_lt e (copyRef_mem hc)
    omega

#print axioms hop_out
#print axioms jump_out
#print axioms fixed_out

end CCV.RowLayout
