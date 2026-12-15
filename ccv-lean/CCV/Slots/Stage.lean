import CCV.Slots.Graph

namespace CCV.Slots.Mix

open CCV.Ball CCV.Spin CCV.Lift
open CCV.Spin.Coordinates (Data decode)

variable {m n L g : Nat} {D e r : Rat}

def Legal (rs : List (Node n)) : Prop := ∀ (i : Nat) q, rs[i]? = some q → legal q

def Spectra (hn : 3 ≤ n) (r : Rat) (rs : List (Node n)) (D : Rat) : Prop :=
  ∀ i, i < rs.length → Lower (1/D) ((rep hn).op (exactAt hn r rs i)) ∧
    Upper D ((rep hn).op (exactAt hn r rs i))

def Residual (hn : 3 ≤ m+1) (r : Rat) (rs : List (Node (m+1))) (y : Nat → Data m) (e : Rat) : Prop :=
  ∀ i q, rs[i]? = some q → Near e ((rep hn).op (decode (y i))) ((rep hn).op (oldRow hn r y q))

variable {hn : 3 ≤ m+1} {rs : List (Node (m+1))} {y : Nat → Data m}

/-- A stage is specified by the exact old-scale spectra and old local errors.
    The endpoint, series coefficients, inverse tests and chains are outputs. -/
structure Stage (hn : 3 ≤ m+1) (r : Rat) (rs : List (Node (m+1))) (y : Nat → Data m)
    (L g : Nat) (D e : Rat) : Prop where
  topo : Topo rs
  valid : Legal rs
  scale : 0 < r
  budget : Budget rs.length L m g D e
  spectra : Spectra hn r rs D
  residual : Residual hn r rs y e

namespace Stage

variable (H : Stage hn r rs y L g D e) {i : Nat}

include H

theorem chain (hi : i < rs.length) :
    Aligned (rep hn) D e (i+1) (exactAt hn r rs i) (tables hn r rs y L i) (ends hn r rs y i) := by
  apply H.topo.row_induction (P := fun k => Aligned (rep hn) D e (k+1)
    (exactAt hn r rs k) (tables hn r rs y L k) (ends hn r rs y k)) hi
  intro k q hq ih
  have hk := (List.getElem?_eq_some_iff.mp hq).1
  have prev (a : Nat) (ha : a ∈ q.refs) := Nat.lt_trans (H.topo k q hq a ha) hk
  have lo := (H.spectra k hk).1
  rw [exact_eq hn r H.topo hq] at lo
  have rawOK := raw_aligned hn (H.budget.weaken (Nat.le_of_lt hk)) H.scale q (H.valid k q hq)
    (exactAt hn r rs) (tables hn r rs y L) (ends hn r rs y) lo
    (fun a ha => (H.spectra a (prev a ha)).1)
    (fun a ha => (ih a ha).pad (H.spectra a (prev a ha)).1 H.budget.err (H.topo k q hq a ha))
  have hr := H.residual k q hq
  rw [← old_eq hn r y L H.topo hq] at hr
  rw [exact_eq hn r H.topo hq, tables_eq hn r y L H.topo hq, ends_eq hn r y H.topo hq,
    ← error_eq hn r y L H.topo hq]
  exact rawOK.freeze lo hr

theorem common (hi : i < rs.length) :
    Aligned (rep hn) D e rs.length (exactAt hn r rs i) (tables hn r rs y L i) (ends hn r rs y i) :=
  (H.chain hi).pad (H.spectra i hi).1 H.budget.err hi

theorem estimate (hi : i < rs.length) :
    Estimate L rs.length D e ((rep hn).op (exactAt hn r rs i)) ((rep hn).op (ends hn r rs y i))
      (fun k => (rep hn).op ((tables hn r rs y L i).coeff k)) :=
  (H.common hi).estimate H.budget.pos H.budget.err H.budget.depth
    (H.spectra i hi).1 (H.spectra i hi).2

theorem tail (hi : i < rs.length) :
    Near (4*D*(1/4)^(L+1)) ((rep hn).op (ends hn r rs y i))
      ((rep hn).op (tables hn r rs y L i).value) := by
  rw [Table.value, (rep hn).op_eval]; exact (H.estimate hi).tail

theorem center (hi : i < rs.length) :
    Near (2*(rs.length : Rat)*D^2*e) ((rep hn).op (decode (y i)))
      ((rep hn).op (exactAt hn r rs i)) := by
  rw [← saved hn r y L H.topo hi]; exact (H.estimate hi).center_error

theorem rounded (hi : i < rs.length) :
    Rounded (rep hn) D g (advance hn r rs y L g i) (ends hn r rs y i) :=
  (H.common hi).round H.budget (H.spectra i hi).1 (H.spectra i hi).2

theorem increment {q : Node (m+1)} (hq : rs[i]? = some q) :
    let u := advance hn r rs y L g
    let z := oldRow hn (r*(9/8)) u q
    Near (charge m g D) (diff ((rep hn).op (decode (u i))) ((rep hn).op z))
      ((rep hn).op (error hn r y i q)) ∧
    Near (e + charge m g D) ((rep hn).op (decode (u i))) ((rep hn).op z) := by
  have hi := (List.getElem?_eq_some_iff.mp hq).1
  have ch := raw_change hn H.budget.pos (r*(9/8)) q (H.valid i q hq)
    (advance hn r rs y L g) (ends hn r rs y)
    (fun j hj => H.rounded (Nat.lt_trans (H.topo i q hq j hj) hi))
  have hr : Err e ((rep hn).op (error hn r y i q)) := by
    rw [show (rep hn).op (error hn r y i q) =
        diff ((rep hn).op (decode (y i))) ((rep hn).op (oldRow hn r y q)) from
      funext ((rep hn).op_sub _ _)]
    exact err_sub_iff_near.mpr (H.residual i q hq)
  have ht := Rat.le_of_lt (reciprocal_pos (Rat.natCast_pos.mpr H.budget.grid))
  apply ch.frozen_step H.budget.scale ht H.budget.small (H.rounded hi).near hr
  intro v; rw [ends_eq hn r y H.topo hq, (rep hn).q_add]

theorem advance_residual :
    Residual hn (r*(9/8)) rs (advance hn r rs y L g) (e + charge m g D) :=
  fun _ _ hq => (H.increment hq).2

end Stage

#print axioms Stage.chain
#print axioms Stage.estimate
#print axioms Stage.tail
#print axioms Stage.center
#print axioms Stage.rounded
#print axioms Stage.increment
#print axioms Stage.advance_residual

end CCV.Slots.Mix
