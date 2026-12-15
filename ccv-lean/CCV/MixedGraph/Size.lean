import CCV.MixedGraph.Layered
import CCV.MixedInvRoute.Budget
import CCV.MixedOut.Bounds

namespace CCV.MixedGraph
open Sharing MixedSchedule MixedBridge
open MixedInput (inputs)
open MixedCoefficients.Ports (plusN plusN_poly)

private theorem add_bound {t a b x y : Nat} (hx : x ≤ (t+2)^a) (hy : y ≤ (t+2)^b) :
    x+y ≤ (t+2)^(max a b + 1) := by
  have he := Nat.le_trans hx (Nat.pow_le_pow_right (by omega) (Nat.le_max_left a b))
  have hf := Nat.le_trans hy (Nat.pow_le_pow_right (by omega) (Nat.le_max_right a b))
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.add_le_add he hf) (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))

private theorem mul_bound {t a b x y : Nat} (hx : x ≤ (t+2)^a) (hy : y ≤ (t+2)^b) :
    x*y ≤ (t+2)^(a+b) := by rw [Nat.pow_add]; exact Nat.mul_le_mul hx hy

private theorem lift_bound {a b x t : Nat} (hx : x ≤ (a+2)^b) (ht : a ≤ t) : x ≤ (t+2)^b :=
  Nat.le_trans hx (Nat.pow_le_pow_left (by omega) _)

theorem coefficient_size : ∃ e, ∀ m P k L, P ≤ L → k+1 ≤ L → inputs m P (k+1) ≤ L →
    produceN m P k ≤ (L+2)^e := by
  obtain ⟨s,hs⟩ := MixedStatic.polynomial
  obtain ⟨r,_,hr⟩ := MixedInvRoute.route_cubic
  obtain ⟨a,ha⟩ := shape_bound
  obtain ⟨p,hp⟩ := plusN_poly Poly.param
  let e := max (25+(25+(max r (a*p)+1))) (25+(25+(25+r))) + 1
  refine ⟨max s e + 1,?_⟩
  intro m P k L ht hk hl
  have h0 := lift_bound (hs m P k) hl
  have h1 : MixedStatic.staticN m P k ≤ (L+2)^s :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..)) h0
  have h2 := lift_bound (hr m P k).1 hl
  have h3 : precision P k + 2 ≤ (L+2)^a :=
    Nat.le_trans (by unfold shape; omega : precision P k + 2 ≤ shape P k) (ha P k L ht hk)
  have h4 : plusN (precision P k) ≤ (L+2)^(a*p) := by
    rw [Nat.pow_mul]
    exact Nat.le_trans (hp _) (Nat.pow_le_pow_left h3 _)
  have hv : variables P (k+1) ≤ (L+2)^25 :=
    Nat.le_trans (Nat.le_add_right _ 2) (Bounds.dimensions ht hk).vars.poly
  exact add_bound h1 (add_bound (mul_bound hv (mul_bound hv (add_bound h2 h4)))
    (mul_bound hv (mul_bound hv (mul_bound hv h2))))

theorem raw_size : ∃ e, ∀ m P k L (hn : 3 ≤ k+1),
    P ≤ L → k+1 ≤ L → inputs m P (k+1) ≤ L → (graph hn m P).size ≤ (L+2)^e := by
  obtain ⟨c,hc⟩ := coefficient_size
  obtain ⟨u,_,hu⟩ := step_budget
  obtain ⟨b,hb⟩ := MixedBoot.polynomial
  let y := 13+(max c u+1)
  refine ⟨max 612 (max b (max y 29+1)+1)+1,?_⟩
  intro m P k L hn ht hk hl
  have h1 := lift_bound (MixedInput.budget_poly m P (k+1)) hl
  have h2 : MixedBoot.cost m P (k+1) ≤ (L+2)^b :=
    Nat.le_trans (Nat.le_add_left ..) (lift_bound (hb m P (k+1)) hl)
  have h3 : stages P ≤ (L+2)^13 :=
    Nat.le_trans (Nat.le_add_right _ (1+2)) (Bounds.dimensions ht hk).steps.poly
  have h4 := mul_bound h3 (add_bound (hc m P k L ht hk hl) (hu P k L ht hk).1)
  have h5 := lift_bound (MixedOut.cost_le m P (k+1)) hl
  rw [(graph_size hn m P).2]
  exact add_bound h1 (add_bound h2 (add_bound h4 h5))

theorem graph_polynomial : ∃ e, ∀ m P k L (hn : 3 ≤ k+1),
    P ≤ L → k+1 ≤ L → inputs m P (k+1) ≤ L → (net hn m P).size ≤ (L+2)^e := by
  obtain ⟨e,he⟩ := raw_size
  refine ⟨max e 0+1+e,?_⟩
  intro m P k L hn ht hk hl
  have hs := he m P k L hn ht hk hl
  have hm : BooleanGraph.height (graph hn m P) (limit m P k) ≤ (L+2)^e :=
    Nat.le_trans (Nat.min_le_right _ _) hs
  exact mul_bound (add_bound hm (Nat.le_refl 1 : 1 ≤ (L+2)^0)) hs

/-- The explicit assignment table may have any fixed polynomial length.
    No comparison, matrix coefficient, or wire address is an advice parameter. -/
theorem envelope (a m P N : Nat) (hm : m ≤ (P+N+2)^a) :
    let L := max (P+N) (inputs m P N)
    L+2 ≤ (P+N+2)^((a+2)*16) := by
  let t := P+N+2
  have ht : 2 ≤ t := by unfold t; omega
  have hp : 0 < t := by omega
  have hy : t ≤ t^(a+1) := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hp)
  have hw : m ≤ t^(a+1) := Nat.le_trans hm (Nat.pow_le_pow_right hp (by omega))
  have hb : t^(a+1)+2 ≤ t^(a+2) := by
    rw [Nat.pow_succ t (a+1)]
    have := Nat.mul_le_mul_left (t^(a+1)) ht
    omega
  have he := (Bounds.external (m := m) (P := P) (N := N) hw (by unfold t at *; omega)
    (by unfold t at *; omega)).2.1.poly
  change max (P+N) (inputs m P N) + 2 ≤ t^((a+2)*16)
  rw [Nat.pow_mul]
  have hd : inputs m P N + 2 ≤ (t^(a+2))^16 := Nat.le_trans he (Nat.pow_le_pow_left hb _)
  have hx : t^(a+2) ≤ (t^(a+2))^16 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.pow_pos (n := a+2) hp) (by decide : 1 ≤ 16)
  have : P+N+2 = t := rfl
  omega

#print axioms coefficient_size
#print axioms graph_polynomial
#print axioms envelope

end CCV.MixedGraph
