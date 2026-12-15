import CCV.MixedDigits.Graph
import CCV.MixedTail.Envelope

namespace CCV.MixedDigits
open Sharing MixedCoefficients.Ports SeriesDag
open Replay (sizeBits)
open MixedSchedule (stages variables)
open MixedInput (inputs numBits)
open MixedBridge (precision)

section Families
variable {m P k j W n : Nat → Nat}

private theorem pow_poly {a : Nat → Nat} (ha : Poly a) (c : Nat) : Poly (fun i => a i ^ c) := by
  obtain ⟨u,hu⟩ := ha
  exact ⟨u*c, fun i => by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (hu i) _⟩

theorem Dictionary.count_poly (hm : Poly m) (hp : Poly P) (hn : Poly n) :
    Poly (fun i => Dictionary.count (m i) (P i) (n i)) := by
  have hs : Short (fun i => Encoding.Extra.Mixed.size (m i) (P i) (n i)) :=
    ((((Poly.const 15).add hm).add hp.twice).add hn).bits
  have ht : Short (fun i => numBits (P i)) := (((Poly.const 17).mul hp).add (Poly.const 1)).bits
  exact pow_poly (((Poly.const 17).add hs).add ht) 12

theorem Term.cost_poly (hw : Poly W) (hn : Poly n) (h : Nat) :
    Poly (fun i => Term.cost (W i) (n i) h) := by
  have ht := hw.add (Poly.const 2)
  have ho : Poly (fun i => Term.opN (W i) (n i)) :=
    (((ht.minus (rounds_short ht)).add (plusN_poly hw)).add (mulN_poly hw)).add (sumN_poly hw hn)
  induction h with
  | zero => exact Poly.const _
  | succ h ih => exact (hn.mul ih).add ho

private theorem dimensions (hp : Poly P) (hk : Poly k) :
    Poly (fun i => precision (P i) (k i)) ∧ Poly (fun i => variables (P i) (k i+1)) := by
  let L := fun i => P i + (k i+1)
  have hl : Poly L := hp.add (hk.add (Poly.const 1))
  obtain ⟨c,hc⟩ := MixedBridge.shape_bound
  constructor
  · apply (pow_poly (hl.add (Poly.const 2)) c).of_le
    intro i
    exact Nat.le_trans (show precision (P i) (k i) ≤ MixedBridge.shape (P i) (k i) by
      unfold MixedBridge.shape; omega) (hc _ _ _ (Nat.le_add_right ..) (Nat.le_add_left ..))
  · apply (pow_poly (hl.add (Poly.const 2)) 25).of_le
    intro i
    exact Nat.le_trans (Nat.le_add_right _ 2) (MixedSchedule.Bounds.parameters (P i) (k i+1)).vars.poly

theorem work_poly (hp : Poly P) (hk : Poly k) (hj : Poly j) :
    Poly (fun i => work (P i) (k i) (j i)) :=
  (dimensions hp hk).1.add (Term.limit_poly (hk.add (Poly.const 1)) hj levels)

theorem bodyN_poly (hm : Poly m) (hp : Poly P) (hk : Poly k) (hj : Poly j) (hw : Poly W) :
    Poly (fun i => bodyN (m i) (P i) (k i) (j i) (W i)) := by
  have hn := hk.add (Poly.const 1)
  obtain ⟨hb,hv⟩ := dimensions hp hk
  have jobs := (Dictionary.count_poly hm hp hn).mul (Term.cost_poly hw hn levels)
  have outputs := MixedStatic.pairBitsN_poly hb (MixedProbe.cost_poly hm hp hn)
  exact (bankN_poly hw hj).add (MixedStatic.tableN_poly hv (jobs.add outputs))

end Families

/-- Bound the common work width as well as every actual gate. The maximum
    used to get one exponent belongs to the proof, not to the generator. -/
def charge (m P k j : Nat) := bodyN m P k j (work P k j) + (2*(work P k j+2)+1)

theorem charge_bound : ∃ e, ∀ m P k j, 0 < P → j ≤ stages P →
    charge m P k j ≤ (inputs m P (k+1)+2)^e := by
  obtain ⟨e,he⟩ := MixedTail.envelope (fun m P k j _ => charge m P k j) (by
    intro m P k j _ hm hp hk hj _
    have hw := work_poly hp hk hj
    exact (bodyN_poly hm hp hk hj hw).add (((hw.add (Poly.const 2)).twice).add (Poly.const 1)))
  refine ⟨14*e, fun m P k j hp hj => Nat.le_trans (he m P k j 0) ?_⟩
  have hu := (MixedSchedule.Bounds.nonempty m (k+1) hp).1
  have hv := MixedSchedule.Bounds.stages_le P
  let L := inputs m P (k+1)
  have ht : 4097 ≤ (L+2)^13 := Nat.le_trans (by decide : 4097 ≤ 2^13)
    (Nat.pow_le_pow_left (Nat.le_add_left ..) _)
  rw [Nat.pow_mul]
  apply Nat.pow_le_pow_left
  rw [Nat.pow_succ _ 13]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right (L+2) ht)
  unfold L; omega

set_option exponentiation.threshold 640 in
theorem gate_polynomial : ∃ e, ∀ m P k j, j ≤ stages P →
    (graph m P k j).size ≤ (inputs m P (k+1)+2)^e := by
  obtain ⟨c,hc⟩ := charge_bound
  have hc' : Poly (fun i => (i+2)^c) := ⟨c, fun _ => Nat.le_refl _⟩
  have hf : Poly (fun i => (i+2)^612) := ⟨612, fun _ => Nat.le_refl _⟩
  obtain ⟨e,he⟩ := hf.add ((Poly.const 2).add hc')
  refine ⟨e, fun m P k j hj => ?_⟩
  rw [graph_size, totalN, ← Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add (MixedInput.budget_poly ..) ?_) (he _)
  rw [gates]
  split
  · exact Nat.le_add_right ..
  next h => exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans
    (hc m P k j (Nat.pos_of_ne_zero h) hj) (Nat.le_add_left ..))

#print axioms Term.cost_poly
#print axioms work_poly
#print axioms bodyN_poly
#print axioms charge_bound
#print axioms gate_polynomial
end CCV.MixedDigits
