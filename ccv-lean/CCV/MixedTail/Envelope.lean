import CCV.Sharing.Poly

namespace CCV.MixedTail
open Sharing

private def peak (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => max (peak f n) (f (n+1))

private theorem attained (f : Nat → Nat) (n : Nat) : ∃ i, i ≤ n ∧ peak f n = f i := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    rcases Nat.le_total (peak f n) (f (n+1)) with h | h
    · exact ⟨n+1,Nat.le_refl _,Nat.max_eq_right h⟩
    · obtain ⟨i,hi,he⟩ := ih
      exact ⟨i,Nat.le_succ_of_le hi,(Nat.max_eq_left h).trans he⟩

private theorem le_peak {i n : Nat} (f : Nat → Nat) (h : i ≤ n) : f i ≤ peak f n := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero h]; exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | ht
    · exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (Nat.le_of_lt_succ ht)) (Nat.le_max_left _ _)

private theorem peak_poly {f : Nat → Nat → Nat}
    (h : ∀ a : Nat → Nat, Poly a → Poly (fun i => f i (a i))) :
    Poly (fun i => peak (f i) i) := by
  let a := fun i => (attained (f i) i).choose
  apply (h a (Poly.param.of_le fun i => (attained (f i) i).choose_spec.1)).of_le
  exact fun i => Nat.le_of_eq (attained (f i) i).choose_spec.2

/-- Turn a family estimate into one uniform exponent over all five shape
    parameters. These finite maxima occur only in the proof, never in a gate. -/
theorem envelope (f : Nat → Nat → Nat → Nat → Nat → Nat)
    (h : ∀ {a b c d e : Nat → Nat}, Poly a → Poly b → Poly c → Poly d → Poly e →
      Poly (fun i => f (a i) (b i) (c i) (d i) (e i))) :
    ∃ k, ∀ m L b p w, f m L b p w ≤ (m+L+b+p+w+2)^k := by
  have hb : Poly (fun i => peak (fun a => peak (fun b => peak (fun c =>
      peak (fun d => peak (f a b c d) i) i) i) i) i) := by
    apply peak_poly; intro a ha
    apply peak_poly; intro b hb
    apply peak_poly; intro c hc
    apply peak_poly; intro d hd
    apply peak_poly; intro e he
    exact h ha hb hc hd he
  obtain ⟨k,hk⟩ := hb
  refine ⟨k,fun m L b p w => ?_⟩
  apply Nat.le_trans _ (hk (m+L+b+p+w))
  apply Nat.le_trans _ (le_peak _ (i := m) (by omega))
  apply Nat.le_trans _ (le_peak _ (i := L) (by omega))
  apply Nat.le_trans _ (le_peak _ (i := b) (by omega))
  apply Nat.le_trans _ (le_peak _ (i := p) (by omega))
  exact le_peak _ (by omega)

#print axioms envelope

end CCV.MixedTail
