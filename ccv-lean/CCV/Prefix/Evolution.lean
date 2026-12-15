import CCV.Prefix.Peak
import CCV.Lift.Slots

namespace CCV.Prefix

/-- The inputs can be presented to the paid rule in any order. The outputs
retain their archive order; the virtual bound itself is permutation invariant. -/
inductive Action (M : Nat) : Bool → List Nat → List Nat → Prop where
  | free {xs ys : List Nat} : (∀ i, top ys i ≤ top xs i) → Action M false xs ys
  | paid {xs ordered ys : List Nat} : xs.Perm ordered → Charge M ordered ys → Action M true xs ys

variable {M n m k : Nat} {before after past xs ys U : List Nat} {b : Bool}

theorem Trace.step (tr : Trace M k before past) (take : before.Perm (xs ++ U))
    (act : Action M b xs ys) (put : after.Perm (U ++ ys)) :
    Trace M (k + [b].countP id) after (past ++ ys) := by
  cases act with
  | free dom => exact .freePart tr take dom put
  | paid sort charge => exact .pay tr (take.trans (List.Perm.append_right U sort)) charge put

theorem Trace.of_evolution {fees : List Bool} (ev : Lift.Evolution (Action M) fees xs past) :
    Trace M (fees.countP id) xs past := by
  induction ev with
  | empty => exact .start
  | snoc _ take act put ih =>
    rw [List.countP_append]
    exact ih.step take act put

variable {G S : Type} {T : G → List S → List S → Prop} {gs : List G} {live saved : List S}

/-- Project certificates that are already attached to wire occurrences. In
particular, repeated values remain separate and a wire may carry several slots. -/
theorem Trace.of_slots (ev : Lift.Evolution T gs live saved) (fee : G → Bool)
    (slots : S → List Nat) (law : ∀ g us vs, T g us vs →
      Action M (fee g) (us.flatMap slots) (vs.flatMap slots)) :
    Trace M (gs.countP fee) (live.flatMap slots) (saved.flatMap slots) := by
  rw [← Lift.fee_count]
  exact Trace.of_evolution ((ev.expand (U := fun g => Action M (fee g)) slots law).project fee
    (fun _ _ _ h => h))

theorem action_peak (scale : 4096*n^3 ≤ M) (hnm : n ≤ m^3) :
    Lift.Peak (Action M) n (fun a => a ≤ 240*M*m) := by
  intro fees now log ev count a ha
  exact (Trace.of_evolution ev).height_le count scale hnm (List.mem_append_right _ ha)

theorem slots_peak {R : Bool → List S → List S → Prop} (slots : S → List Nat)
    (law : ∀ b us vs, R b us vs → Action M b (us.flatMap slots) (vs.flatMap slots))
    (scale : 4096*n^3 ≤ M) (hnm : n ≤ m^3) :
    Lift.Peak R n (fun x => ∀ a ∈ slots x, a ≤ 240*M*m) := by
  intro fees now log ev count x hx a ha
  exact action_peak scale hnm _ _ _ (ev.expand slots law) count a
    (List.mem_flatMap.mpr ⟨x, hx, ha⟩)

#print axioms Trace.step
#print axioms Trace.of_evolution
#print axioms Trace.of_slots
#print axioms action_peak
#print axioms slots_peak

end CCV.Prefix
