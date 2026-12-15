import CCV.Four.Charge
import CCV.Capacity.History

namespace CCV.Four

/-- Slotwise growth, with the order and the lower bound retained. -/
inductive Growth : List Rat → List Rat → Prop where
  | nil : Growth [] []
  | cons {x y : Rat} {xs ys : List Rat} :
      0 < x → x ≤ y → y ≤ x + 2 → Growth xs ys → Growth (x :: xs) (y :: ys)

variable {xs ys us vs : List Rat} {n : Nat} {w : Fin n → Rat} {x t : Rat}

theorem Growth.append (h : Growth xs ys) (k : Growth us vs) : Growth (xs ++ us) (ys ++ vs) := by
  induction h with
  | nil => exact k
  | cons hx lo hi _ ih => exact .cons hx lo hi ih

theorem Growth.paid (h : Growth xs ys) : Capacity.Paid xs ys := by
  induction h with
  | nil => exact .nil
  | cons hx lo hi _ ih => exact .cons (Rat.le_trans (Rat.le_of_lt hx) lo) hi ih

theorem Growth.output_pos (h : Growth xs ys) : ∀ y ∈ ys, 0 < y := by
  induction h with
  | nil => simp
  | cons hx lo hi _ ih => exact List.forall_mem_cons.mpr ⟨by grind, ih⟩

theorem Growth.scalar (hx : 0 < x) (ht : 0 ≤ t) (ht' : t ≤ 2) : Growth [x] [x + t] :=
  .cons hx (by grind) (Rat.add_le_add_left.mpr ht') .nil

theorem Growth.full (hn : 2 ≤ n) (hw : Full w) (ht : 0 ≤ t) (ht' : t ≤ 2) :
    Growth [a w, b w] [a (charge w t), b (charge w t)] := by
  obtain ⟨_, ha, hlo, hhi⟩ := charge_slots hn hw ht
  rw [ha]
  exact .cons hw.a_pos (by grind) (Rat.add_le_add_left.mpr ht')
    (.cons hw.b_pos hlo (Rat.le_trans hhi (Rat.add_le_add_left.mpr ht')) .nil)

theorem uniform_small (hn : 2 ≤ n) (ht : t = 1 ∨ t = 1 / sigma n) :
    Full (uniform n t) ∧ Capacity.Small [a (uniform n t), b (uniform n t)] := by
  obtain ⟨hw, ha, hb⟩ := initial_slots hn ht
  refine ⟨hw, ?_⟩
  exact List.forall_mem_cons.mpr ⟨⟨Rat.le_of_lt hw.a_pos, ha⟩,
    List.forall_mem_singleton.mpr ⟨Rat.le_of_lt hw.b_pos, hb⟩⟩

#print axioms Growth.full
#print axioms Growth.paid
#print axioms uniform_small

end CCV.Four
