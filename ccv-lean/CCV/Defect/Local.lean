import CCV.Defect.Circuit
import CCV.Defect.Error
import CCV.Defect.Weight

namespace CCV.Defect

def Gate.weight (B : Nat) (y : Values) : Gate → Rat
  | .avg a b p => quant B (theta p (y a) (y b))
  | _ => 0

def weights (G : Net) (B : Nat) (y : Values) : Values := fun v => (G v).weight B y

/-- Exact change of the local ratio. In an average it uses the unrounded weight. -/
def Gate.change (v : Nat) (y z : Values) : Gate → Rat
  | .src b => (z v / y v) / factor b
  | .recip a => (z v / y v) * (z a / y a)
  | .avg a b p => (z v / y v) / mix (theta p (y a) (y b)) (z a / y a) (z b / y b)

def Gate.charge : Gate → Rat
  | .src _ => 8
  | .recip _ => 16
  | .avg _ _ _ => 18

structure RowUpdate (B : Nat) (y z s : Values) (v : Nat) (g : Gate) : Prop where
  equation : s v = g.ratio (g.weight B y) s
  lo : 8 / 9 ≤ s v
  hi : s v ≤ 9 / 8
  mult : Multiplier (tau B) (z v / y v) (s v)

variable {G : Net} {m v B : Nat} {y z s : Values} {g : Gate}

theorem weights_range (hg : Ordered G m) (hy : Positive y m) (B : Nat) (hv : v < m) :
    0 ≤ weights G B y v ∧ weights G B y v ≤ 1 := by
  have h := hg v hv
  unfold weights
  cases e : G v with
  | src b | recip b => exact ⟨Rat.le_refl, by change (0 : Rat) ≤ 1; decide⟩
  | avg a b p =>
    rw [e] at h
    have ht := theta_range h.2.2.1 h.2.2.2 (hy a (Nat.lt_trans h.1 hv))
      (hy b (Nat.lt_trans h.2.1 hv))
    exact quant_range B ht.1 ht.2

theorem local_change (hg : Ordered G m) (hy : Positive y m) (j : Nat) (hv : v < m) :
    localRatio G (j+1) z v / localRatio G j y v = (G v).change v y z := by
  have h := hg v hv
  unfold localRatio
  cases e : G v with
  | src b => rw [Gate.value, Gate.value, local_update, source_step, Gate.change]
  | recip a => exact recip_update _ _ _ _
  | avg a b p =>
    rw [e] at h
    rw [Gate.value, Gate.value, local_update, mix_update h.2.2.1 h.2.2.2
      (hy a (Nat.lt_trans h.1 hv)) (hy b (Nat.lt_trans h.2.1 hv)), Gate.change]

theorem RowUpdate.pos (h : RowUpdate B y z s v g) : 0 < s v := by
  have h1 := h.lo
  have h2 : (0 : Rat) < 8 / 9 := by decide +kernel
  grind

theorem RowUpdate.rate_pos (h : RowUpdate B y z s v g) : 0 < z v / y v := by
  have h1 := h.mult.lo
  have h2 : (0 : Rat) < 1 / 2 := by decide +kernel
  grind

theorem RowUpdate.rate (h : RowUpdate B y z s v g) : E (8*tau B) (z v / y v) (s v) :=
  h.mult.err.toE8 h.mult.lo h.lo

theorem RowUpdate.change (hv : g.Valid v) (hy : Positive y v) (h : RowUpdate B y z s v g)
    (parents : ∀ a, a < v → RowUpdate B y z s a (G a)) :
    E (g.charge * tau B) (g.change v y z) 1 := by
  cases g with
  | src b =>
    have eq : s v = factor b := h.equation
    rw [Gate.charge, Gate.change, ← eq]
    exact h.rate.ratio h.pos
  | recip a =>
    have ha := parents a hv
    have hm := h.rate.mul ha.rate h.rate_pos h.pos ha.rate_pos ha.pos
    have eq : s v = 1 / s a := h.equation
    have one : s v * s a = 1 := by rw [eq, Rat.div_mul_cancel (Rat.ne_of_gt ha.pos)]
    rw [one, show 8*tau B + 8*tau B = 16*tau B by grind] at hm
    exact hm
  | avg a b p =>
    have ha := parents a hv.1
    have hb := parents b hv.2.1
    have ht := theta_range hv.2.2.1 hv.2.2.2 (hy a hv.1) (hy b hv.2.1)
    obtain ⟨hq, hqt, ht1, htq⟩ := quant_bounds B ht.1 ht.2
    have eq : s v = mix (quant B (theta p (y a) (y b))) (s a) (s b) := h.equation
    have err := h.mult.err
    rw [eq] at err
    have he := mix_E18 err ha.mult.err hb.mult.err h.mult.lo ha.mult.lo hb.mult.lo
      ha.lo ha.hi hb.lo hb.hi hq hqt ht1 htq
    exact he.ratio (mix_pos ht.1 ht.2 ha.rate_pos hb.rate_pos)

theorem local_budget (hg : Ordered G m) (hy : Positive y m)
    (rows : ∀ i, i < m → RowUpdate B y z s i (G i)) (j : Nat) (hv : v < m) :
    E ((G v).charge * tau B) (localRatio G (j+1) z v / localRatio G j y v) 1 := by
  rw [local_change hg hy j hv]
  exact RowUpdate.change (hg v hv) (hy.restrict (Nat.le_of_lt hv)) (rows v hv)
    (fun a ha => rows a (Nat.lt_trans ha hv))

theorem local_budget18 (hg : Ordered G m) (hy : Positive y m) (hz : Positive z m)
    (rows : ∀ i, i < m → RowUpdate B y z s i (G i)) (j : Nat) (hv : v < m) :
    E (18 * tau B) (localRatio G (j+1) z v / localRatio G j y v) 1 := by
  have hp := Rat.mul_pos (local_pos hg hz (j+1) hv) (Rat.inv_pos.mpr (local_pos hg hy j hv))
  have hc : (G v).charge ≤ 18 := by
    cases G v with
    | src _ => exact (by decide : (8 : Rat) ≤ 18)
    | recip _ => exact (by decide : (16 : Rat) ≤ 18)
    | avg _ _ _ => exact Rat.le_refl
  exact (local_budget hg hy rows j hv).mono hp (by decide)
    (Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt (binary_pos B)))

#print axioms weights_range
#print axioms local_change
#print axioms local_budget
#print axioms local_budget18

end CCV.Defect
