import CCV.Congruence.Core
import CCV.Slots.Kraus

namespace CCV.Congruence

open CCV.Ball CCV.Spin CCV.Model CCV.Lift CCV.Lift.Mixed

variable {n : Nat} {V : Type} [Space V] {R : Rep n V}
    {F : Mat n → Mat n} {H : Mat n → Mat n → Mat n}

/-- Substitution into a two-parent row, without a new node in the DAG. -/
theorem Kraus.substitute (h : Kraus R F) :
    ∀ {G}, Slots.Kraus R G → Slots.Kraus R (fun A B => F (G A B)) := by
  induction h with
  | ident => exact fun h => h
  | direct c eq =>
    intro G hg
    apply hg.transform c 1 (by decide)
    intro A B t u
    rw [Rat.one_mul]; exact eq _ u t
  | sandwich S => exact fun h => h.sandwich S
  | scale _ hr ih => exact fun h => (ih h).scale hr
  | plus _ _ ih ik => exact fun h => (ih h).plus (ik h)
  | comp _ _ ih ik => exact fun h => ih (ik h)

theorem Kraus.toSlots (h : Kraus R F) : Slots.Kraus R (fun A _ => F A) :=
  h.substitute (Slots.Kraus.left R)

theorem BiKraus.toSlots (h : BiKraus R H) : Slots.Kraus R H := by
  obtain ⟨F, G, hf, hg, he⟩ := h
  exact (hf.toSlots.plus (hg.substitute (Slots.Kraus.right R))).congr (fun A B => (he A B).symm)

/-- Both bounds refer to the *unscaled* row applied to identities, not to
    the values of the parents at scale one. -/
structure Normalized (R : Rep n V) (H : Mat n → Mat n → Mat n) : Prop where
  row : Slots.Kraus R H
  lower : Lower (1/4) (R.op (H (scalar 1) (scalar 1)))
  upper : Upper 2 (R.op (H (scalar 1) (scalar 1)))

namespace Normalized

open CCV.Slots (Term)

variable {A B X Y : Mat n} {l D δ : Rat}

theorem weights (h : Normalized R H) :
    ∃ is : List (Term V), (∀ i ∈ is, 0 ≤ i.w) ∧
      (∀ A B, R.op (H A B) = weightedRow (W := fun _ => V) is Term.w Term.c
        (Term.pick (R.op A) (R.op B))) ∧
      Lower (1/4) (weightedRow (W := fun _ => V) is Term.w Term.c (fun _ => id)) ∧
      Upper 2 (weightedRow (W := fun _ => V) is Term.w Term.c (fun _ => id)) := by
  obtain ⟨is, hi⟩ := h.row
  refine ⟨is, fun i _ => i.nonneg, hi, ?_⟩
  have t := And.intro h.lower h.upper
  rw [hi, show R.op (scalar 1) = id from funext R.op_one] at t
  unfold Term.act Term.pick at t
  simpa only [ite_self] using t

theorem sandwich (h : Normalized R H) (ha : Sandwich l (R.op A) (R.op X))
    (hb : Sandwich l (R.op B) (R.op Y)) : Sandwich l (R.op (H A B)) (R.op (H X Y)) := by
  obtain ⟨is, hw, eq, _⟩ := h.weights
  rw [eq, eq]
  apply Sandwich.weightedRow (W := fun _ => V) Term.c hw
  intro i _; unfold Term.pick; split <;> assumption

theorem near (h : Normalized R H) (hδ : 0 ≤ δ) (ha : Near δ (R.op A) (R.op X))
    (hb : Near δ (R.op B) (R.op Y)) : Near (2*δ) (R.op (H A B)) (R.op (H X Y)) := by
  obtain ⟨is, hw, eq, _, hu⟩ := h.weights
  rw [eq, eq]
  apply near_weightedRow_of_upper (W := fun _ => V) Term.c hδ hw _ hu
  intro i _; unfold Term.pick; split <;> assumption

theorem change (h : Normalized R H) (ha : Near δ (R.op A) (R.op X))
    (hb : Near δ (R.op B) (R.op Y)) : RowChange D δ (R.op (H A B)) (R.op (H X Y)) :=
  h.row.change h.upper ha hb

end Normalized

/-- Unary rows ignore the second parent; no dummy address is introduced. -/
def LinearRows (R : Rep n V) : Prop :=
  (∀ a : Linear n, UnOK (.lin a) → Normalized R (fun A _ => (unitAlg R).un (.lin a) A)) ∧
  (∀ b : Binary n, BinOK b → Normalized R ((unitAlg R).bin b))

#print axioms Kraus.substitute
#print axioms BiKraus.toSlots
#print axioms Normalized.weights
#print axioms Normalized.sandwich
#print axioms Normalized.near
#print axioms Normalized.change

end CCV.Congruence
