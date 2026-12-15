import CCV.NamedCursor.Layout
import CCV.NamedCursor.Splice
import CCV.NamedCursor.Last

namespace CCV.NamedCursor.Plan
open Replay NamedGraph
open CCV.MuxCursor (Code)

variable (P : Plan) (f c : Code)

def pair := Join.program P.base P.contact P.degree f c
def stitch := Join.program P.offset P.route P.degree (P.pair f c) (Last.program P.count P.degree)

theorem stitch_radius : P.degree ≤ (P.stitch f c).radius := Join.radius_le ..

variable {z i : Nat}

theorem first_fit (hi : i < (P.first z).size) : i < (z+2)^P.degree :=
  Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_add_right ..)
    (Nat.le_trans (Nat.le_add_right ..) (P.size z)))

theorem prefix_size (z : Nat) : (P.prefixDag z).size = (P.first z).size + (P.middle z).size := rfl
theorem total_size (z : Nat) : (P.family z).size = (P.prefixDag z).size + (P.tail z).size := rfl

theorem first_spec (hi : i < (P.first z).size) (hf : f.Spec z i ((P.first z).gate i)) :
    (P.stitch f c).Spec z i ((P.family z).gate i) := by
  have hp : i < (P.prefixDag z).size := Nat.lt_of_lt_of_le hi (Nat.le_add_right ..)
  exact Join.old_spec (R := P.tail z) (wire := P.bridge z) (P.offset_eq z) hp
    (Join.old_spec (R := P.middle z) (wire := P.connect z) (P.first_eq z) hi hf)

theorem middle_spec (hi : i < (P.middle z).size) (hc : c.Spec z i ((P.middle z).gate i)) :
    (P.stitch f c).Spec z ((P.first z).size+i) ((P.family z).gate ((P.first z).size+i)) := by
  have hp : (P.first z).size+i < (P.prefixDag z).size := Nat.add_lt_add_left hi _
  have hid := Nat.lt_of_lt_of_le hp (Nat.le_trans (Nat.le_add_right ..) (P.size z))
  exact Join.old_spec (R := P.tail z) (wire := P.bridge z) (P.offset_eq z) hp
    (Join.new_spec (P.first_eq z) (fun j _ => P.contact_eq z j) (P.contact_lt z) hi hid hc)

theorem tail_spec (hi : i < (P.tail z).size) :
    (P.stitch f c).Spec z ((P.prefixDag z).size+i) ((P.family z).gate ((P.prefixDag z).size+i)) := by
  have hid : (P.prefixDag z).size+i < (z+2)^P.degree :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (P.size z)
  exact Join.new_spec (P.offset_eq z) (fun j _ => P.route_eq z j) (P.route_lt z) hi hid
    (Last.spec (q := P.count) hi (Nat.lt_of_le_of_lt (Nat.le_add_left ..) hid))

theorem middle_gate (hi : i < (P.middle z).size) :
    (P.family z).gate ((P.first z).size+i) =
      shift (P.first z).size (P.connect z) ((P.middle z).gate i) := by
  have hp : (P.first z).size+i < (P.prefixDag z).size := Nat.add_lt_add_left hi _
  change (splice (P.prefixDag z) (P.tail z) (P.bridge z)).gate ((P.first z).size+i) = _
  rw [splice, Sharing.extend_gate_old _ _ hp]
  exact splice_gate (P.contact_lt z) hi

theorem tail_gate (hi : i < (P.tail z).size) :
    (P.family z).gate ((P.prefixDag z).size+i) =
      shift (P.prefixDag z).size (P.bridge z) ((P.tail z).gate i) :=
  splice_gate (P.route_lt z) hi

/-- The two component programs see their own local IDs. The last segment
    (including both banks of rewired inputs) requires no external program. -/
theorem stitch_spec
    (hf : ∀ j, j < (P.first z).size → f.Spec z j ((P.first z).gate j))
    (hc : ∀ j, j < (P.shape.family z).size → c.Spec z j ((P.shape.family z).gate j))
    (i : Nat) (hi : i < (P.family z).size) : (P.stitch f c).Spec z i ((P.family z).gate i) := by
  by_cases h₀ : i < (P.first z).size
  · exact P.first_spec f c h₀ (hf _ h₀)
  by_cases h₁ : i < (P.prefixDag z).size
  · have hj : i - (P.first z).size < (P.middle z).size := by rw [P.prefix_size] at h₁; omega
    have h := P.middle_spec f c hj (hc _ hj)
    rwa [Nat.add_sub_of_le (Nat.le_of_not_lt h₀)] at h
  · have hj : i - (P.prefixDag z).size < (P.tail z).size := by rw [P.total_size] at hi; omega
    have h := P.tail_spec f c hj
    rwa [Nat.add_sub_of_le (Nat.le_of_not_lt h₁)] at h

theorem stitch_uniform
    (hf : ∀ z j, j < (P.first z).size → f.Spec z j ((P.first z).gate j))
    (hc : ∀ z j, j < (P.shape.family z).size → c.Spec z j ((P.shape.family z).gate j)) :
    let a := P.stitch f c
    LogUniform a.gen P.family a.exponent a.budget :=
  (P.stitch f c).uniform P.degree (P.stitch_radius f c) P.size P.inputs
    (fun z => P.stitch_spec f c (hf z) (hc z))

#print axioms middle_gate
#print axioms tail_gate
#print axioms first_spec
#print axioms middle_spec
#print axioms tail_spec
#print axioms stitch_uniform

end CCV.NamedCursor.Plan
