import CCV.NamedCursor.Splice
import CCV.LayerCursor.Recode

namespace CCV.DraftCursor
open Replay IndexExpr NamedGraph MuxCursor
open IndexExpr.Shape (dim)

/-- One fixed program answers all gate IDs, including gates off output paths.
    The length field is a checked expression in the same size parameter. -/
structure Driven (D : Nat → Dag) (e : Expr 0) : Prop where
  span : ∀ z, dim e z = (D z).size
  source : ∃ a : Code, ∀ z i, i < (D z).size → a.Spec z i ((D z).gate i)

theorem dim_lt (e : Expr 0) (z : Nat) : dim e z < (z+2)^(e.degree 0) :=
  (e.small_of_bound 0 z (fun _ => 0) (fun i => i.elim0) (Nat.le_refl _)).lt

namespace Driven
variable {A B : Nat → Dag} {a b : Expr 0}

theorem polynomial (h : Driven A a) (z : Nat) : (A z).size ≤ (z+2)^(a.degree 0) := by
  rw [← h.span z]
  exact Nat.le_of_lt (dim_lt a z)

theorem join (ha : Driven A a) (hb : Driven B b) (pins : Expr 1) (wire : Nat → Nat → Nat)
    (hp : ∀ z j, j < (B z).inputs → pins.eval z (arg j) = wire z j)
    (hw : ∀ z j, j < (B z).inputs → wire z j < (A z).size) :
    Driven (fun z => splice (A z) (B z) (wire z)) (a+b) := by
  have he (z : Nat) : dim (a+b) z = (splice (A z) (B z) (wire z)).size := by
    change dim a z + dim b z = _
    rw [ha.span, hb.span]; rfl
  obtain ⟨f,hf⟩ := ha.source
  obtain ⟨g,hg⟩ := hb.source
  let r := (a+b).degree 0
  refine ⟨he, NamedCursor.Join.program a pins r f g, ?_⟩
  intro z i hi
  by_cases old : i < (A z).size
  · exact NamedCursor.Join.old_spec (ha.span z) old (hf z i old)
  have hlt : i < (z+2)^r := Nat.lt_trans hi (by rw [← he]; exact dim_lt _ _)
  rw [splice_size] at hi
  have hj : i-(A z).size < (B z).size := by omega
  have eq := Nat.add_sub_of_le (Nat.le_of_not_lt old)
  have h := NamedCursor.Join.new_spec (a := f) (r := r) (ha.span z) (hp z) (hw z) hj
    (by rwa [eq]) (hg z _ hj)
  rwa [eq] at h

def level (a d : Expr 0) := (Form.ofExpr d).least (.ofExpr a)
def count (a d : Expr 0) := ((level a d + 1) * Form.ofExpr a).term
def upper (a d : Expr 0) := (level a d * Form.ofExpr a).term

theorem upper_eq (ha : Driven A a) {d : Expr 0} {D : Nat → Nat}
    (hd : ∀ z, dim d z = D z) (z : Nat) :
    dim (upper a d) z = BooleanGraph.height (A z) (D z) * (A z).size := by
  have eq : dim (upper a d) z = min (dim d z) (dim a z) * dim a z :=
    (level a d * Form.ofExpr a).spec z (fun _ => 0)
  rw [eq, hd, ha.span]; rfl

theorem layer (ha : Driven A a) (d : Expr 0) (D : Nat → Nat)
    (hd : ∀ z, dim d z = D z) :
    Driven (fun z => BooleanGraph.bounded (A z) (D z)) (count a d) := by
  have he (z : Nat) : dim (count a d) z = (BooleanGraph.bounded (A z) (D z)).size := by
    have eq : dim (count a d) z = (min (dim d z) (dim a z) + 1) * dim a z :=
      ((level a d + 1) * Form.ofExpr a).spec z (fun _ => 0)
    rw [eq, hd, ha.span]; rfl
  obtain ⟨f,hf⟩ := ha.source
  let r := (count a d).degree 0
  refine ⟨he, LayerCursor.Recode.lift f a r, ?_⟩
  intro z i hi
  have hlt : i < (z+2)^r := Nat.lt_trans hi (by rw [← he]; exact dim_lt _ _)
  have hs : 0 < (A z).size := by
    change i < _ * (A z).size at hi
    exact Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hi; omega
  have h := LayerCursor.Recode.spec f a r hlt (g := (A z).gate (i%(A z).size))
  rw [ha.span] at h
  exact h (hf z _ (Nat.mod_lt _ hs))

#print axioms join
#print axioms layer

end Driven
end CCV.DraftCursor
