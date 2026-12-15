import CCV.Lift.Slots
import CCV.Lift.MixedLaws

namespace CCV.Lift.Mixed

open CCV.Model

variable {N : Nat} {V : Type} {A : Ops N V} {x : Nat → Bool}

def fee : Gate N → Bool
  | .neg _ | .dual _ | .cmp .. | .meetJoin .. | .pack .. | .split .. => true
  | _ => false

/-- Ideal slots occur in output order. In particular, pairing and the
leading products cannot be witnessed by unrelated lists. -/
def Update (A : Ops N V) (xs zs : List V) : Prop :=
  ∃ ys, 1 ≤ xs.length ∧ xs.length ≤ 4 ∧ ys.length = xs.length ∧
    (∀ y ∈ ys, A.positive y) ∧ Products A xs ys ∧ Paired A ys zs ∧
    (∀ z ∈ zs, A.positive z)

abbrev SlotStep (A : Ops N V) := Move (Small A) (Update A)

theorem on_slots (laws : SlotLaws A) (g : Gate N) (cs ds : List (Ticket N V)) (s : Step A x g cs ds) :
    SlotStep A (fee g) (A.collect cs) (A.collect ds) := by
  cases s with
  | pad | drop => exact .discard
  | copy => exact .perm (.refl _)
  | perm _ _ _ _ hp => exact .perm (by simpa [Ops.collect] using hp)
  | source orig sm =>
    have free : fee g = false := by cases orig <;> rfl
    rw [free]
    exact .source (by simpa [Ops.collect] using sm)
  | paid r prod form pair =>
    have paid : fee g = true := by cases r <;> rfl
    rw [paid]
    obtain ⟨lo, hi, eq⟩ := r.arity
    refine .pay ⟨_, lo, hi, eq, ?_, prod, Paired.collect pair, ?_⟩
    · intro y hy
      obtain ⟨d, hd, hm⟩ := List.mem_flatMap.mp hy
      exact (form d hd).positive y hm
    · intro z hz
      obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hz
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact (laws.charge (form d hd)).1.positive z hm

theorem slots (laws : SlotLaws A) {gs : List (Gate N)} {d : Store (Ticket N V)}
    (h : History Gate.refs (Step A x) gs d) :
    Evolution (SlotStep A) (gs.map fee) (A.collect (History.active d))
      (A.collect (History.saved d)) := by
  have e := h.evolution.expand (U := fun g => SlotStep A (fee g)) A.slots
    (fun g cs ds s => on_slots laws g cs ds s)
  exact e.project fee (fun _ _ _ t => t)

theorem slot_bound (laws : SlotLaws A) {gs : List (Gate N)} {d : Store (Ticket N V)}
    (h : History Gate.refs (Step A x) gs d) {n : Nat} {good : V → Prop}
    (cap : gs.length ≤ n) (peak : Peak (SlotStep A) n good) :
    ∀ c ∈ History.saved d, ∀ y ∈ A.slots c, good y := by
  have paid : (gs.map fee).countP id ≤ n := by
    rw [fee_count]
    exact Nat.le_trans List.countP_le_length cap
  intro c hc y hy
  exact peak _ _ _ (slots laws h) paid y (List.mem_flatMap.mpr ⟨c, hc, hy⟩)

#print axioms on_slots
#print axioms slots
#print axioms slot_bound

end CCV.Lift.Mixed
