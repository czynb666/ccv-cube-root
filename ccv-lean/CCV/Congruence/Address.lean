import CCV.Congruence.Network

namespace CCV.Congruence

open CCV.Ball CCV.Spin CCV.Model CCV.Lift CCV.Lift.Mixed
open CCV.Slots (Term)

variable {n i : Nat} {V : Type} [Space V] {R : Rep n V} {row : Row (lang n)}

def IsLinear : Row (lang n) → Prop
  | .src _ | .un .inv _ => False
  | .un (.lin _) _ | .bin _ _ _ => True

/-- The witness is outside both quantifiers: the parent addresses, maps and
    weights do not depend on the scale or on the parent data. -/
def Expansion (R : Rep n V) (row : Row (lang n)) : Prop :=
  ∃ (is : List (Term V)) (p : Term V → Nat),
    (∀ t ∈ is, p t ∈ row.refs ∧ 0 ≤ t.w) ∧
    (∀ (r : Rat) (A : Nat → Mat n),
      (row.eval (alg (ops R) (scalar r)) (fun j => some (A j))).map R.op =
        some (weightedRow (W := fun _ => V) is Term.w Term.c (fun t => R.op (A (p t))))) ∧
    Lower (1/4) (weightedRow (W := fun _ => V) is Term.w Term.c (fun _ => id)) ∧
    Upper 2 (weightedRow (W := fun _ => V) is Term.w Term.c (fun _ => id))

private theorem pick_eq (R : Rep n V) (A : Nat → Mat n) (j k : Nat) :
    Term.pick (V := V) (R.op (A j)) (R.op (A k)) =
      fun t => R.op (A (Term.pick j k t)) := by
  funext t; unfold Term.pick; split <;> rfl

theorem expansion (hf : RowForm R row) (hl : IsLinear row) : Expansion R row := by
  cases row with
  | src => contradiction
  | un a j =>
    cases a with
    | inv => contradiction
    | lin a =>
      change Normalized R (fun A _ => (unitAlg R).un (.lin a) A) at hf
      obtain ⟨is, hw, he, hb⟩ := hf.weights
      refine ⟨is, Term.pick j j, ?_, ?_, hb⟩
      · intro t ht; exact ⟨by simp [Term.pick, Row.refs], hw _ ht⟩
      · intro r A
        exact congrArg some (by rw [← pick_eq R A j j]; exact he (A j) (A j))
  | bin b j k =>
    change Normalized R ((unitAlg R).bin b) at hf
    obtain ⟨is, hw, he, hb⟩ := hf.weights
    refine ⟨is, Term.pick j k, ?_, ?_, hb⟩
    · intro t ht
      refine ⟨?_, hw _ ht⟩
      unfold Term.pick; split <;> simp [Row.refs]
    · intro r A
      exact congrArg some (by rw [← pick_eq R A j k]; exact he (A j) (A k))

theorem compiled_expansion (hn : 3 ≤ n) {x : Nat → Bool} {gs : List (Gate n)}
    {s : Store (Val n)} (h : run x gs = some s) (hi : (net x gs).rows[i]? = some row)
    (hl : IsLinear row) : Expansion (tensorRep hn) row :=
  expansion (compiled_linear hn h hi).2 hl

theorem Expansion.near (he : Expansion R row) {δ r : Rat} (hδ : 0 ≤ δ)
    {A B : Nat → Mat n} {X Y : Mat n}
    (hx : row.eval (alg (ops R) (scalar r)) (fun j => some (A j)) = some X)
    (hy : row.eval (alg (ops R) (scalar r)) (fun j => some (B j)) = some Y)
    (h : ∀ j ∈ row.refs, Near δ (R.op (A j)) (R.op (B j))) : Near (2*δ) (R.op X) (R.op Y) := by
  obtain ⟨is, p, hw, eq, _, hu⟩ := he
  have ha := eq r A
  have hb := eq r B
  rw [hx, Option.map_some] at ha
  rw [hy, Option.map_some] at hb
  rw [Option.some.inj ha, Option.some.inj hb]
  exact near_weightedRow_of_upper (W := fun _ => V) Term.c hδ (fun i hi => (hw i hi).2)
    (fun i hi => h (p i) (hw i hi).1) hu

#print axioms compiled_expansion
#print axioms Expansion.near

end CCV.Congruence
