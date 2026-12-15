import CCV.MixedInput.Base

namespace CCV.MixedInput
open Model Sharing Encoding.Extra.Mixed Lift.Mixed

variable {N p q i : Nat} {gs : List (Gate N)} {g : Gate N}

/-- Zero-based root within an emitted block. Only the tag and the side
    matter, even when the payload is an entire permutation table. -/
def addressOffset (p : Nat) : Nat → Option Nat
  | 1 | 2 | 3 | 8 | 9 | 10 => if p % 2 = 0 then some 2 else none
  | 6 | 14 => if p % 2 = 0 then some 6 else none
  | 7 | 13 => some (if p % 2 = 0 then 9 else 16)
  | 11 => if p % 2 = 0 then some 7 else none
  | 12 => if p % 2 = 0 then some 0 else none
  | 15 => some (if p % 2 = 0 then 8 else 15)
  | _ => none

private theorem port_snoc (x : Env) (ys : List (Gate N)) (g : Gate N) (hp : p / 2 = ys.length) :
    (net x (ys ++ [g])).ports.out p =
      match copyRef p g with
      | some q => some (((net x ys).ports.out q).getD 0)
      | none => (addressOffset p (code g).tag).map ((net x ys).rows.length + ·) := by
  have hl : p = 2 * ys.length ↔ p % 2 = 0 := by omega
  have hr : p = 2 * ys.length + 1 ↔ p % 2 ≠ 0 := by omega
  simp only [net, Lift.compile_snoc, Lift.Net.append, Store.push, Lift.compile_time, hl, hr]
  cases g
  case' const b => cases b
  case' load u => cases u
  all_goals
    by_cases he : p % 2 = 0 <;>
      simp [he, copyRef, addressOffset, code, Lift.Block.flatten, Lift.appendOne, emit,
        Lift.Mixed.compare, seed, out, rawExpr, Lift.Expr.flatten]

private theorem port_take (x : Env) (hi : i ≤ gs.length) (hp : p < 2*i) :
    (net x gs).ports.out p = (net x (gs.take i)).ports.out p := by
  have old := (Lift.compile_prefix Gate.refs (emit x) (gs.take i) (gs.drop i)).2
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hi] at old
  exact old p hp

/-- A used port has a real archived address. The compiler's fallback in
    `Expr.port` is therefore unreachable for any legal copy. -/
private theorem copy_address (x : Env) (hw : WellTyped gs) (e : gs[i]? = some g)
    (hq : q ∈ g.refs) : q < 2*i ∧
      some (((net x (gs.take i)).ports.out q).getD 0) = (net x gs).ports.out q := by
  have hi := (List.getElem?_eq_some_iff.mp e).1
  obtain ⟨u, hu⟩ := (wellTyped_iff_run x gs).mp hw
  have eq := List.take_append_drop (i + 1) gs
  rw [List.take_add_one, e, Option.toList_some, List.append_assoc, List.singleton_append] at eq
  have lt := (run_equation (x := x) (s := u) (eq.symm ▸ hu)).1 q hq
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)] at lt
  have used : q ∈ (net x gs).ports.used := by
    rw [net, Lift.compile_used]
    exact List.mem_flatMap.mpr ⟨g, List.mem_iff_getElem?.mpr ⟨i, e⟩, hq⟩
  obtain ⟨r, er⟩ := (wiring hu).2.2.1.usedOut q used
  refine ⟨lt, ?_⟩
  rw [← port_take x (Nat.le_of_lt hi) lt, er, Option.getD_some]

private theorem port_case (x : Env) (hw : WellTyped gs) (e : gs[p / 2]? = some g) :
    match copyRef p g with
    | some q => q < p ∧ (net x gs).ports.out p = (net x gs).ports.out q
    | none => (net x gs).ports.out p = (addressOffset p (code g).tag).map
        ((net x (gs.take (p / 2))).rows.length + ·) := by
  have hi := (List.getElem?_eq_some_iff.mp e).1
  have hl : p / 2 = (gs.take (p / 2)).length := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have eq := port_take x (i := p / 2 + 1) (p := p) hi (by omega)
  rw [List.take_add_one, e, Option.toList_some, port_snoc x _ g hl] at eq
  cases hc : copyRef p g with
  | none => rw [hc] at eq; exact eq
  | some q =>
    have hq : q ∈ g.refs := by
      cases g <;> simp [copyRef] at hc
      simpa [Gate.refs] using hc.2.symm
    obtain ⟨lt, old⟩ := copy_address x hw e hq
    rw [hc] at eq
    exact ⟨by omega, eq.trans old⟩

theorem address_jump (x : Env) (hw : WellTyped gs) (k p : Nat) :
    (net x gs).ports.out p = (net x gs).ports.out (RowLayout.jump k (hop gs) p) := by
  induction k generalizing p with
  | zero =>
    rw [RowLayout.jump, hop]
    cases e : gs[p / 2]? with
    | none => rfl
    | some g =>
      rw [Option.bind_some]
      cases hc : copyRef p g with
      | none => rfl
      | some q =>
        have h := port_case x hw e
        rw [hc] at h
        exact h.2
  | succ k ih => exact (ih p).trans (ih _)

theorem address_fixed (x : Env) (hw : WellTyped gs) (e : gs[p / 2]? = some g)
    (hf : hop gs p = p) :
    (net x gs).ports.out p = (addressOffset p (code g).tag).map
      ((net x (gs.take (p / 2))).rows.length + ·) := by
  have h := port_case x hw e
  rw [hop, e, Option.bind_some] at hf
  cases hc : copyRef p g with
  | none => rw [hc] at h; exact h
  | some q =>
    rw [hc, Option.getD_some] at hf
    rw [hc] at h
    exact False.elim (Nat.ne_of_lt h.1 hf)

#print axioms address_jump
#print axioms address_fixed

end CCV.MixedInput
