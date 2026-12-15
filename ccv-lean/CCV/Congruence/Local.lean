import CCV.Congruence.LocalBounds

namespace CCV.Congruence

open CCV.Ball CCV.Spin CCV.Model CCV.Lift CCV.Lift.Mixed

variable {n : Nat} {V : Type} [Space V] (R : Rep n V)

private theorem at_one {e : Expr (lang n)} {A : Mat n} (h : A = scalar 1)
    (build : UnitBound R A → UnitExpr R e A) : UnitExpr R e (scalar 1) := by
  subst A
  exact build (UnitBound.one R)

private theorem unit_low : UnitExpr R (.src .low) (scalar 1) :=
  at_one R inv_one (fun h => .src .low h)

private theorem unit_seed (t : Val n) : UnitExpr R (seed t) (scalar 1) := by
  have eq : (unitAlg R).bin (.seed t) (scalar 1) (scalar 1) = scalar 1 := by
    change add (scl 1 ((ops R).proj t)) (scl 1 (sub (scalar 1) ((ops R).proj t))) = _
    rw [scl_one, scl_one, Spin.Mixed.add_compl]
  exact at_one R eq (fun h => .bin (.seed t) (.src .high (UnitBound.one R)) (unit_low R) trivial h)

private theorem unit_perm {f : Fin n → Fin n} (hf : AtomPermutation f) (p : Nat) :
    UnitExpr R (.un (.lin (.perm f)) (.port p)) (scalar 1) :=
  at_one R (Spin.Mixed.perm_scalar hf 1) (fun h => .un (.lin (.perm f)) (.port p) hf h)

/-- The raw root uses `raw_bounds`; its proper subexpressions need separate tests. -/
theorem unit_raw_expr (hn : 3 ≤ n) (f : Form n) (p q : Nat)
    (hf : ∀ i j, f = .pack i j → i ≠ j) :
    UnitExpr R (rawExpr f p q) (Spin.Mixed.rawUnit f) := by
  have root := UnitBound.of_raw R (raw_bounds R hn f hf)
  rw [← Spin.Mixed.raw_unit R (by omega) f] at root ⊢
  have ipt (k : Nat) : UnitExpr R (.un .inv (.port k)) (inv (scalar 1)) := by
    refine .un .inv (.port k) trivial ?_
    change UnitBound R (inv (scalar 1))
    rw [inv_one]
    exact UnitBound.one R
  cases f with
  | neg => exact ipt p
  | dual => exact .un (.lin .dual) (ipt p) trivial root
  | meet =>
    refine .un .inv (.bin .add (ipt p) (ipt q) trivial ?_) trivial root
    change UnitBound R (add (inv (scalar 1)) (inv (scalar 1)))
    rw [inv_one, add_scalar]
    exact UnitBound.of_raw R (raw_bounds R hn .join (by simp))
  | join => exact .bin .add (.port p) (.port q) trivial root
  | pack i j => exact .bin (.pack i j) (.port p) (.port q) (hf i j rfl) root
  | splitP i =>
    refine .un .inv (.un (.lin (.ellP i)) (ipt p) trivial ?_) trivial root
    change UnitBound R (scalar (ellP i (inv (scalar 1))))
    rw [inv_one, ellP_scalar]
    exact UnitBound.one R
  | splitQ i => exact .un (.lin (.scaledQ i)) (.port p) trivial root

/-- Both low sources are actual leaves. The `addLc` row uses the same form as the raw tree. -/
theorem unit_out (hn : 3 ≤ n) (f : Form n) (p q : Nat)
    (hf : ∀ i j, f = .pack i j → i ≠ j) : UnitExpr R (out f p q) (scalar 1) := by
  let A := Spin.Mixed.rawUnit f
  obtain ⟨hs, hi⟩ := UnitBound.shift_inv R (raw_bounds R hn f hf)
  have shifted : UnitExpr R (.bin .add (rawExpr f p q) (.src .low)) (add A (scalar 1)) :=
    .bin .add (unit_raw_expr R hn f p q hf) (unit_low R) trivial hs
  have eq : (unitAlg R).bin (.addLc f) (inv (add A (scalar 1))) (scalar 1) = scalar 1 := by
    change add (inv (add A (scalar 1))) (scl 1 ((ops R).lc f)) = scalar 1
    rw [scl_one, Spin.Mixed.lc_eq R (by omega)]
    exact Spin.Mixed.add_compl _
  refine at_one R inv_one (fun h => .un .inv ?_ trivial h)
  exact at_one R eq (fun h => .bin (.addLc f) (.un .inv shifted trivial hi) (unit_low R) trivial h)

theorem local_unit (hn : 3 ≤ n) : LocalUnit R := by
  intro x g w z hz
  cases g with
  | pad | drop _ => exact ⟨trivial, trivial⟩
  | input i => exact ⟨unit_seed R (.bit (x i)), trivial⟩
  | const b => exact ⟨unit_seed R (.bit b), trivial⟩
  | load u => exact ⟨unit_seed R (.plane u), trivial⟩
  | copy p => exact ⟨UnitExpr.port (R := R) p, trivial⟩
  | perm f p =>
    rw [Gate.eval] at hz
    split at hz
    · rename_i ok
      exact ⟨unit_perm R ((atomTable_nodup_iff f).mp ok) p, trivial⟩
    · contradiction
  | neg p => exact ⟨unit_out R hn .neg p p (by simp), trivial⟩
  | dual p => exact ⟨unit_out R hn .dual p p (by simp), trivial⟩
  | cmp p q | meetJoin p q =>
    exact ⟨unit_out R hn .meet p q (by simp), unit_out R hn .join p q (by simp)⟩
  | pack i j p q =>
    rw [Gate.eval] at hz
    split at hz
    · rename_i hij
      exact ⟨unit_out R hn (.pack i j) p q (by intro a b h; cases h; exact hij), trivial⟩
    · contradiction
  | split i p =>
    exact ⟨unit_out R hn (.splitP i) p p (by simp), unit_out R hn (.splitQ i) p p (by simp)⟩

#print axioms unit_raw_expr
#print axioms unit_out
#print axioms local_unit

end CCV.Congruence
