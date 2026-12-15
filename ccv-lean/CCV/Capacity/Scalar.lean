import CCV.Capacity.History
import CCV.Lift.Boolean

namespace CCV.Capacity

open CCV.Lift CCV.Lift.Scalar CCV.Lift.Scalar.Positive CCV.Model

variable {m n : Nat} {x y a b u v : PosRat}

theorem ideal_products (h : Ideal x y a b) : Products [x.val,y.val] [a.val,b.val] := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [product, Rat.mul_one]
    have e : a.val * b.val = x.val * y.val := congrArg PosRat.val h.product
    rw [e]; exact Rat.le_refl
  · intro ws hw lo hi
    rw [List.length_cons, List.length_cons, List.length_nil] at hi
    obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp (show ws.length = 1 by omega)
    have mem := List.singleton_sublist.mp hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    simp only [List.length_singleton, product, elem, Rat.mul_one, Rat.zero_add]
    rw [Rat.add_comm]
    rcases mem with rfl | rfl
    · exact h.left
    · exact h.right

theorem scalar_replacement (h : Two x y u v) : Replacement [x.val,y.val] [u.val,v.val] := by
  obtain ⟨a,b,ab,au,bv⟩ := h
  have bound {z w : PosRat} (c : Charge z w) : w.val ≤ z.val + 2 := by
    exact Rat.le_trans (show w.val ≤ z.val + (half : PosRat).val from c.bound.2)
      (Rat.add_le_add_left.mpr (by decide +kernel))
  exact ⟨by simp, by simp, _, ideal_products ab, .cons (Rat.le_of_lt u.pos) (bound au)
    (.cons (Rat.le_of_lt v.pos) (bound bv) .nil)⟩

theorem scalar_move {g : Bool} {xs ys : List PosRat} (h : SlotStep PosRat g xs ys) :
    SlotMove g (xs.flatMap (fun x => [x.val])) (ys.flatMap (fun y => [y.val])) := by
  cases h with
  | source h =>
    subst ys
    apply Move.source
    change Small [(one : PosRat).val]
    intro z hz
    rw [List.mem_singleton.mp hz]
    decide +kernel
  | discard => exact .discard
  | perm p => exact .perm (List.Perm.flatMap_right _ p)
  | pay h =>
    obtain ⟨x,y,u,v,rfl,rfl,h⟩ := h
    exact .pay (scalar_replacement h)

/-- Margin for every archived slot, for the actual C168 `SlotStep` relation. -/
theorem scalar_peak (hm : 0 < m) (hnm : n ≤ m^3) :
    Peak (SlotStep PosRat) n (fun d => (2 : Rat)^18 * d.val < (9/8 : Rat)^(4096*m)) := by
  intro fees now past ev count d hd
  have h := ev.expand (U := SlotMove) (fun x => [x.val]) (fun _ _ _ => scalar_move)
  exact rational_peak hm hnm _ _ _ h count d.val (List.mem_flatMap.mpr ⟨d,hd,.head _⟩)

open PosRat

theorem scalar_margin (hm : 0 < m) (hnm : n ≤ m^3) {B : PosRat} (hb : B.val ≤ (2 : Rat)^18) :
    Peak (SlotStep PosRat) n (fun d => (B * d).val < (scale (4096*m)).val) := by
  intro fees now past ev count d hd
  exact Rat.not_le.mp fun bad => Rat.not_le.mpr (scalar_peak hm hnm _ _ _ ev count d hd)
    (Rat.le_trans bad (Rat.mul_le_mul_of_nonneg_right hb (Rat.le_of_lt d.pos)))

variable {w : Nat → Bool} {gs : List BGate} {s : Store Bool}

theorem boolean_separation (hm : 0 < m) (hnm : n ≤ m^3) (h : bRun w gs = some s)
    (count : gs.countP BGate.isCmp ≤ n) {p : Nat} {bit : Bool} (hp : s.out p = some bit) :
    ∃ i X, (net w gs).ports.out p = some i ∧ i < (net w gs).rows.length ∧
      read (alg (scale (4096*m))) (net w gs).rows i = some X ∧
      (if bit then 4 < X.val else X.val < (4 : Rat)⁻¹) :=
  separation h count (scalar_margin hm hnm (B := four) (by decide +kernel)) hp

/-- Only an arithmetic observation guarantee remains for approximate readout. -/
theorem boolean_readout (hm : 0 < m) (hnm : n ≤ m^3) (h : bRun w gs = some s)
    (count : gs.countP BGate.isCmp ≤ n) {B : PosRat} (hb : B.val ≤ (2 : Rat)^18)
    (obs : Nat → Option PosRat)
    (accuracy : ∀ i X, read (alg (scale (4096*m))) (net w gs).rows i = some X →
      ∃ Y, obs i = some Y ∧ X ≤ B * Y ∧ Y ≤ B * X) (p : Nat) :
    (((net w gs).ports.out p).bind obs).map bit = s.out p :=
  CCV.Lift.Scalar.readout h count (scalar_margin hm hnm hb) obs accuracy p

def exactAnswer (m : Nat) (w : Nat → Bool) (gs : List BGate) (p : Nat) : Option Bool :=
  ((net w gs).sample (alg (scale (4096*m))) p).map bit

theorem exactAnswer_correct (hm : 0 < m) (hnm : n ≤ m^3) (h : bRun w gs = some s)
    (count : gs.countP BGate.isCmp ≤ n) : exactAnswer m w gs = s.out := by
  funext p
  apply boolean_readout hm hnm h count (B := one) (by decide +kernel)
    (read (alg (scale (4096*m))) (net w gs).rows) _ p
  intro i X hi
  exact ⟨X,hi,by rw [one_mul]; exact le_refl _,by rw [one_mul]; exact le_refl _⟩

#print axioms scalar_replacement
#print axioms scalar_peak
#print axioms scalar_margin
#print axioms boolean_separation
#print axioms boolean_readout
#print axioms exactAnswer_correct

end CCV.Capacity
