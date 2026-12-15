import CCV.Lift.Slots
import CCV.Lift.ScalarStep

namespace CCV.Lift.Scalar

open CCV.Model Positive

variable {F : Type} [Positive F]

def PairUpdate (xs ys : List F) : Prop :=
  ∃ x y u v, xs = [x,y] ∧ ys = [u,v] ∧ Two x y u v

abbrev SlotStep (F : Type) [Positive F] :=
  Move (fun xs : List F => xs = [one]) PairUpdate

theorem slots {gs : List BGate} {d : Store F} (h : History BGate.refs Step gs d) :
    Evolution (SlotStep F) (gs.map BGate.isCmp) (History.active d) (History.saved d) := by
  apply h.evolution.project
  intro g xs ys ht
  cases e : g.isCmp with
  | true => exact .pay (ht.charged e)
  | false =>
    rcases ht.free e with rfl | ⟨rfl, rfl⟩ | rfl
    · exact .discard
    · exact .source rfl
    · exact .perm (.refl _)

/-- Elementary fallback bound. It only uses the first leading product and
is not the sharper historical bound from the manuscript. -/
def coarse : Nat → F
  | 0 => one
  | k + 1 => coarse k + coarse k + half

theorem coarse_step (n : Nat) : coarse (F := F) n ≤ coarse (n + 1) :=
  le_trans (le_add_left _ _) (le_add_left _ _)

theorem coarse_mono {m n : Nat} (h : m ≤ n) : coarse (F := F) m ≤ coarse n := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (coarse_step _)

theorem coarse_history {fees : List Bool} {now past : List F}
    (e : Evolution (SlotStep F) fees now past) :
    ∀ a ∈ now ++ past, a ≤ coarse (fees.countP id) := by
  refine Move.invariant e (fun k a => a ≤ coarse k)
    (fun hn ha => le_trans ha (coarse_mono hn)) ?_ ?_
  · rintro _ rfl a ha
    rw [List.mem_singleton.mp ha]
    exact le_refl _
  · rintro k _ _ ⟨x, y, u, v, rfl, rfl, a, b, ab, au, bv⟩ old t ht
    have hh := add_mono (old x (by simp)) (old y (by simp))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact le_trans au.bound.2 (add_mono (le_trans ab.left hh) (le_refl _))
    · exact le_trans bv.bound.2 (add_mono (le_trans ab.right hh) (le_refl _))

theorem coarse_peak (n : Nat) : Peak (SlotStep F) n (fun a => a ≤ coarse n) := by
  intro fees now past e hn a ha
  exact le_trans (coarse_history e a (List.mem_append_right _ ha)) (coarse_mono hn)

#print axioms slots
#print axioms coarse_history
#print axioms coarse_peak

end CCV.Lift.Scalar
