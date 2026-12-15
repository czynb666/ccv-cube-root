import CCV.Four.Growth
import CCV.Four.Index
import CCV.Four.Law
import CCV.Model.Plane

namespace CCV.Four

open CCV.Model

/-- One direction of a plane certificate. Negative directions use the same
weights in the complementary basis, with the two outputs interchanged. -/
inductive Dir (n : Nat) where
  | empty
  | atom (i : Fin n) (x : Rat)
  | full (w : Fin n → Rat)

namespace Dir

variable {n : Nat} {u v : Dir n} {t : Rat}

def tag : Dir n → Plane n
  | .empty => .bot
  | .atom i _ => .atom i
  | .full _ => .top

def losses : Dir n → List Rat
  | .empty => []
  | .atom _ x => [x]
  | .full w => slots w

def Valid : Dir n → Prop
  | .empty => True
  | .atom _ x => 0 < x
  | .full w => Full w

theorem count (u : Dir n) : u.losses.length = u.tag.rank := by cases u <;> rfl

theorem pos (h : u.Valid) : ∀ x ∈ u.losses, 0 < x := by
  cases u with
  | empty => simp [losses]
  | atom i x => exact List.forall_mem_singleton.mpr h
  | full w => exact Full.slots_pos h

def fork : Dir n → Dir n → Dir n × Dir n
  | .empty, v => (.empty, v)
  | .atom i x, .empty => (.empty, .atom i x)
  | .full w, .empty => (.empty, .full w)
  | .atom i x, .atom j y =>
    if i = j then (.atom i (x+y), .atom i (x*y/(x+y)))
    else (.empty, .full (plus (spike i y) (spike j x)))
  | .full w, .atom i x | .atom i x, .full w => (.atom i (x + r w i), .full (atomK w i x))
  | .full w, .full v => (.full (plus w v), .full (twoK w v))

theorem fork_tags (u v : Dir n) :
    (u.fork v).1.tag = u.tag.meet v.tag ∧ (u.fork v).2.tag = u.tag.join v.tag := by
  cases u <;> cases v <;> simp [fork, tag, Plane.meet, Plane.join]
  rename_i i x j y
  by_cases h : i = j <;> simp [h]

theorem fork_valid (hn : 3 ≤ n) (hu : u.Valid) (hv : v.Valid) :
    (u.fork v).1.Valid ∧ (u.fork v).2.Valid := by
  cases u with
  | empty => exact ⟨trivial, hv⟩
  | atom i x =>
    change 0 < x at hu
    cases v with
    | empty => exact ⟨trivial, hu⟩
    | atom j y =>
      change 0 < y at hv
      rw [fork]
      split <;> rename_i h
      · have hp : 0 < x+y := by grind
        refine ⟨hp, ?_⟩
        change 0 < x*y/(x+y)
        rw [Rat.div_def]; exact Rat.mul_pos (Rat.mul_pos hu hv) (Rat.inv_pos.mpr hp)
      · exact ⟨trivial, (packed_slots_swap hn h hu hv).1⟩
    | full w => exact ⟨atomDen_pos hv i hu, Full.atomK hv i hu⟩
  | full w =>
    change Full w at hu
    cases v with
    | empty => exact ⟨trivial, hu⟩
    | atom i x => exact ⟨atomDen_pos hu i hv, hu.atomK i hv⟩
    | full v => exact ⟨hu.plus hv, hu.twoK hv⟩

theorem fork_conserved (hn : 3 ≤ n) (hu : u.Valid) (hv : v.Valid) :
    Conserved (u.losses ++ v.losses) ((u.fork v).1.losses ++ (u.fork v).2.losses) := by
  cases u with
  | empty => exact Conserved.refl (pos hv)
  | atom i x =>
    change 0 < x at hu
    cases v with
    | empty => exact Conserved.refl (pos (u := .atom i x) hu)
    | atom j y =>
      change 0 < y at hv
      rw [fork]
      split <;> rename_i h
      · exact Conserved.parallel hu hv
      · obtain ⟨_, ha, hb⟩ := packed_slots_swap hn h hu hv
        simp only [losses, slots, ha, hb]
        exact Conserved.parallel hu hv
    | full w => exact (full_atom hv i hu).perm List.perm_append_comm (.refl _)
  | full w =>
    change Full w at hu
    cases v with
    | empty => exact Conserved.refl hu.slots_pos
    | atom i x => exact full_atom hu i hv
    | full v => exact full_full hu hv

def bump (t : Rat) : Dir n → Dir n
  | .empty => .empty
  | .atom i x => .atom i (x+t)
  | .full w => .full (charge w t)

theorem bump_tag (t : Rat) (u : Dir n) : (bump t u).tag = u.tag := by cases u <;> rfl

theorem bump_spec (hn : 2 ≤ n) (hu : u.Valid) (ht : 0 ≤ t) (ht' : t ≤ 2) :
    (bump t u).Valid ∧ Growth u.losses (bump t u).losses := by
  cases u with
  | empty => exact ⟨trivial, .nil⟩
  | atom i x =>
    change 0 < x at hu
    exact ⟨show 0 < x + t by grind, .scalar hu ht ht'⟩
  | full w => exact ⟨full_charge hn hu ht, .full hn hu ht ht'⟩

def relabel (f : Fin n → Fin n) : Dir n → Dir n
  | .empty => .empty
  | .atom i x => .atom (f i) x
  | .full w => .full (push f w)

theorem relabel_spec {f : Fin n → Fin n} (hf : ((List.finRange n).map f).Nodup) (hu : u.Valid) :
    (relabel f u).Valid ∧ (relabel f u).tag = u.tag.permute f ∧ (relabel f u).losses = u.losses := by
  cases u with
  | empty => exact ⟨trivial, rfl, rfl⟩
  | atom i x => exact ⟨hu, rfl, rfl⟩
  | full w =>
    obtain ⟨hp, ha, hb⟩ := relabel_slots hu hf
    exact ⟨hp, rfl, by simp only [relabel, losses, slots, ha, hb]⟩

#print axioms fork_tags
#print axioms fork_valid
#print axioms fork_conserved
#print axioms bump_spec
#print axioms relabel_spec

end Dir

end CCV.Four
