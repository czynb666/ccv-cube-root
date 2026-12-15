import CCV.Sharing.Layers
import CCV.Sharing.BackendQuery

namespace CCV.Sharing
open Words Replay

variable {k t w b h i j : Nat}

theorem lane_unpack (i : Nat) (hj : j < w) :
    (i*w+j)/w = i ∧ (i*w+j)%w = j := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hj),
    Nat.div_eq_of_lt hj, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.zero_add]
  exact ⟨rfl, rfl⟩

private def Top (dep : Nat → Nat) (b h : Nat) (g : Nat → Gate) : Prop :=
  (∀ i, i < slots h → dep (b+i) = (g i).fold
    (fun _ => 0) (fun _ => 0) (fun _ x y => max x y + 1) dep) →
  ∀ i, i < slots h → dep (b+i) ≤ dep (root b h)

private theorem top_pad (dep : Nat → Nat) (b h : Nat) (g : Gate) :
    Top dep b h (padGate h g) := by
  intro he i hi
  by_cases e : i = slots h - 1
  · subst i; exact Nat.le_refl _
  · rw [he i hi, padGate, ite_eq_right e]
    exact Nat.zero_le _

private theorem top_node {dep : Nat → Nat} {l r : Nat → Gate} (op : Op)
    (hl : Top dep b h l) (hr : Top dep (b+slots h) h r) :
    Top dep b (h+1) (nodeGate h b op l r) := by
  intro he i hi
  have hs := slots_step h
  have z := he (slots h + slots h) (by omega)
  simp only [nodeGate, ite_eq_right (show ¬ slots h + slots h < slots h by omega),
    Nat.lt_irrefl, ite_false, Gate.fold] at z
  have er : root b (h+1) = b + (slots h + slots h) := by unfold root; omega
  rw [er]
  by_cases left : i < slots h
  · have q := hl (fun j hj => by simpa only [nodeGate, ite_eq_left hj] using he j (by omega)) i left
    omega
  by_cases right : i < slots h + slots h
  · have q := hr (fun j hj => by
      simpa only [nodeGate, ite_eq_right (show ¬ slots h+j < slots h by omega),
        ite_eq_left (show slots h+j < slots h+slots h by omega), Nat.add_sub_cancel_left,
        ← Nat.add_assoc] using he (slots h+j) (by omega)) (i-slots h) (by omega)
    rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_lt left)] at q
    omega
  · rw [show i = slots h+slots h by omega]
    exact Nat.le_refl _

private theorem top_slot (dep : Nat → Nat) (src : Bus) (b h : Nat) (e : Expr) :
    Top dep b h (slot src h e b) := by
  induction h generalizing b e with
  | zero =>
    intro _ i hi
    change i < 1 at hi
    rw [show i = 0 by omega]
    exact Nat.le_refl _
  | succ h ih =>
    cases e <;> rw [slot]
    · exact top_pad _ _ _ _
    · exact top_pad _ _ _ _
    all_goals exact top_node _ (ih _ _) (ih _ _)

namespace Layers
variable (a : Layers)

def base (t i : Nat) := a.inputs + t*a.stride + i*slots a.height

/-- Local address interface. Zero-width rows do not produce any query. -/
def query (u : Nat) : Gate :=
  if u < a.inputs then .inp u else
    let r := u - a.inputs
    let t := r / a.stride
    let i := r % a.stride / slots a.height
    let j := r % a.stride % slots a.height
    slot (a.wire a.inputs id) a.height (a.body t i) (a.base t i) j

theorem query_eq (ok : a.Valid k) {u : Nat} (hu : u < (a.dag k).size) :
    (a.dag k).gate u = a.query u :=
  extend_decode (d := inputsDag a.inputs) (a.compiled ok []).1 hu

theorem unpack (hu : a.inputs ≤ j) (hj : j < (a.dag k).size) :
    let r := j - a.inputs
    let t := r / a.stride
    let i := r % a.stride / slots a.height
    let s := r % a.stride % slots a.height
    t < k ∧ i < a.width ∧ s < slots a.height ∧ j = a.base t i + s := by
  rw [dag_size, size] at hj
  have hr : j - a.inputs < k*a.stride := by omega
  obtain ⟨ht, hi, hw, _⟩ := parB_decode (k := k) (n := a.stride)
    a.inputs (a.row a.inputs id) hr
  obtain ⟨hl, hs, hz, _⟩ := parB_decode (k := a.width) (n := slots a.height)
    (a.inputs + (j-a.inputs)/a.stride*a.stride)
    (fun i => patch a.height (a.body 0 i) id) hi
  rw [Nat.add_sub_of_le hu] at hw
  exact ⟨ht,hl,hs,hw.trans hz⟩

theorem base_lt (ht : t < k) (hi : i < a.width) (hj : j < slots a.height) :
    a.base t i+j < (a.dag k).size := by
  rw [base, dag_size, size, Nat.add_assoc, Nat.add_assoc]
  exact Nat.add_lt_add_left (lane_bound ht (lane_bound hi hj)) _

theorem gate_at (ok : a.Valid k) (ht : t < k) (hi : i < a.width) (hj : j < slots a.height) :
    (a.dag k).gate (a.base t i + j) =
      slot (a.wire a.inputs id) a.height (a.body t i) (a.base t i) j := by
  obtain ⟨e1,e2⟩ := lane_unpack t (show i*slots a.height+j < a.stride from lane_bound hi hj)
  obtain ⟨e3,e4⟩ := lane_unpack i hj
  have eq : a.base t i+j = a.inputs + (t*a.stride + (i*slots a.height+j)) := by
    unfold base; omega
  rw [query_eq a ok (a.base_lt ht hi hj), query, ite_eq_right (by unfold base; omega)]
  simp only [eq, Nat.add_sub_cancel_left, e1, e2, e3, e4]

/-- Even internal and dummy gates respect the depth budget. -/
theorem all_depth (ok : a.Valid k) {u : Nat} (hu : u < (a.dag k).size) :
    (a.dag k).depth u ≤ k*(a.height+1) := by
  by_cases h : u < a.inputs
  · have g : (a.dag k).gate u = .inp u := by rw [query_eq a ok hu, query, ite_eq_left h]
    rw [(a.dag k).depth_inp hu g]
    exact Nat.zero_le _
  obtain ⟨ht,hi,hj,r⟩ := a.unpack (Nat.le_of_not_lt h) hu
  suffices ∀ t, t < k → ∀ i, i < a.width → ∀ j, j < slots a.height →
      (a.dag k).depth (a.base t i+j) ≤ k*(a.height+1) by
    exact Nat.le_trans (Nat.le_of_eq (congrArg (a.dag k).depth r)) (this _ ht _ hi _ hj)
  intro t ht i hi j hj
  have lc : a.count t + i < a.count k := by
    unfold count
    rw [Nat.add_assoc]
    exact Nat.add_lt_add_left (lane_bound ht hi) _
  have d := (a.correct ok [] lc).2.2
  rw [wire_row] at d
  refine Nat.le_trans (top_slot (a.dag k).depth (a.wire a.inputs id) (a.base t i) a.height
    (a.body t i) ?_ j hj) d
  intro y hy
  rw [(a.dag k).depth_eq (a.base_lt ht hi hy), a.gate_at ok ht hi hy]

theorem realizes_iff (ok : a.Valid k) (g : Gen) (p : List Bool) (w s : Nat) :
    g.Realizes p (a.dag k) w s ↔ InputRuns g p w s a.inputs ∧
      ∀ t, t < k → ∀ i, i < a.width → ∀ j, j < slots a.height →
        GateRuns g p w s (a.base t i+j)
          (slot (a.wire a.inputs id) a.height (a.body t i) (a.base t i) j) := by
  constructor
  · intro h
    refine ⟨((fromInputs_realizes_iff (a.compiled ok []).1).mp h).1, ?_⟩
    intro t ht i hi j hj
    rw [← a.gate_at ok ht hi hj]
    exact h _ (a.base_lt ht hi hj)
  · rintro ⟨hp,h⟩ u hu
    by_cases hi : u < a.inputs
    · rw [a.query_eq ok hu, query, ite_eq_left hi]
      exact hp u hi
    obtain ⟨ht,hl,hj,eq⟩ := a.unpack (Nat.le_of_not_lt hi) hu
    have x := h _ ht _ hl _ hj
    rw [← a.gate_at ok ht hl hj, ← eq] at x
    exact x

#print axioms query_eq
#print axioms gate_at
#print axioms all_depth
#print axioms realizes_iff

end Layers
end CCV.Sharing
