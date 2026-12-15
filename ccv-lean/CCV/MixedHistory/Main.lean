import CCV.MixedHistory.History

namespace CCV.MixedHistory
open Replay HistoryVerifier

theorem controls : ∃ e d, ∀ m P k, 3 ≤ k+1 →
    (device e d m P k).Implements (legal m P (k+1)) (work e d m P k) := by
  obtain ⟨e,c,hb⟩ := FullGraph.budget
  obtain ⟨d,hd⟩ := FullGraph.depth c
  exact ⟨e,d,fun m P _ hn => implements hn hb hd m P⟩

/-- Verifiable descriptions, with only physical bit ports available to
    the schedule. The two controls are fixed even before the alphabet,
    machine and supplier. Only the coefficient depends on those choices. -/
theorem verifiable_descriptions :
    ∃ (e c d : Nat) (hb : FullGraph.Budget e c) (hd : FullGraph.Depth c d),
      ∀ (M : Machine) (g : Gen) (R a k : Nat) (hn : 3 ≤ k+1), ∃ K : Nat,
      ∀ (x : List Bool) (l p U m P : Nat), 1 ≤ l →
        let T := x.length^l
        P ≤ R*(T+1) → m ≤ (T+2)^a → supply M g x T p U m P (k+1) →
        ∀ (t : Fin (T+1)) (q : Bit M T),
          solve hn hb hd g x p U m P t q = some (truth x t q) ∧
          (simulation e d M g x T p U m P k).Measured t q
            (K * (p + U + Capacity.blocks T * sizeBits T ^ 4)) := by
  obtain ⟨e,c,hb⟩ := FullGraph.budget
  obtain ⟨d,hd⟩ := FullGraph.depth c
  refine ⟨e,c,d,hb,hd,?_⟩
  intro M g R a k hn
  refine ⟨coefficient M g e d R a k,?_⟩
  intro x l p U m P hl T hp hm ok t q
  exact history hn hb hd (clock_ge hl x.length) hp hm ok t q

/-- In this specialization the packet dimensions are functions of the
    input length alone; the supplier is asked for the full padded shape. -/
theorem padded (M : Machine) (g : Gen) (R a k l : Nat) (hn : 3 ≤ k+1) (hl : 1 ≤ l) :
    ∃ e d K, ∀ (x : List Bool) (p U : Nat),
      let T := x.length^l
      let P := R*(T+1)
      let m := (T+2)^a
      supply M g x T p U m P (k+1) → ∀ (t : Fin (T+1)) (q : Bit M T),
        (simulation e d M g x T p U m P k).Measured t q (K * order T p U 4) := by
  obtain ⟨e,c,d,hb,hd,h⟩ := verifiable_descriptions
  obtain ⟨K,hK⟩ := h M g R a k hn
  refine ⟨e,d,K,?_⟩
  intro x p U T P m ok t q
  exact (hK x l p U m P hl (Nat.le_refl _) (Nat.le_refl _) ok t q).2

#print axioms selector_eq
#print axioms reply_bits
#print axioms legal_iff
#print axioms runs
#print axioms implements
#print axioms controls
#print axioms supply_iff
#print axioms solve_spec
#print axioms history
#print axioms bounded_run
#print axioms verifiable_descriptions
#print axioms padded

end CCV.MixedHistory
