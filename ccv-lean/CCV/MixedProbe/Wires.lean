import CCV.MixedProbe.Base
import CCV.MixedSchedule.Route

namespace CCV.MixedProbe

open Words Sharing MixedInput Encoding.Extra.Mixed
open MixedSchedule.Route (PanelWires)

/-- The panel follows the raw inputs in row-major order, without copying either. -/
def cables (m n N : Nat) (raw : Bus) (panel : RowLayout.Grid) : Bus := fun k =>
  if k < inputs m n N then raw k
  else panel ((k - inputs m n N) / pitch n) ((k - inputs m n N) % pitch n)

def wired (m n N h : Nat) (raw : Bus) (panel : RowLayout.Grid) (e : Expr) : Build Nat :=
  patch h (Encoding.Circuit.clip (span m n N) e) (cables m n N raw panel)

variable {m n N z d h : Nat} {b : Data m n N} {v : Trace} {raw : Bus} {panel : RowLayout.Grid}

private theorem cables_rep (hr : Rep v b.env z d (inputs m n N) raw Expr.var)
    (hp : PanelWires v b.env z d b panel) :
    Rep v (v.val ∘ cables m n N raw panel) z d (span m n N) (cables m n N raw panel) Expr.var := by
  intro k hk
  suffices cables m n N raw panel k < z ∧ v.dep (cables m n N raw panel k) ≤ d from
    ⟨this.1, rfl, this.2⟩
  by_cases lt : k < inputs m n N
  · rw [cables, ite_eq_left lt]
    exact ⟨(hr k lt).lt, (hr k lt).depth⟩
  · have pos : 0 < pitch n := Nat.succ_pos _
    have hw : k - inputs m n N < bands n * pitch n := by
      unfold span MixedInput.width at hk
      omega
    have bit := hp _ ((Nat.div_lt_iff_lt_mul pos).mpr hw) _ (Nat.mod_lt (k - inputs m n N) pos)
    rw [cables, ite_eq_right lt]
    exact ⟨bit.lt, bit.depth⟩

private theorem cables_connected (hr : Rep v b.env z d (inputs m n N) raw Expr.var)
    (hp : PanelWires v b.env z d b panel) :
    Connected b (RowLayout.truncate (span m n N) (v.val ∘ cables m n N raw panel)) := by
  constructor
  · intro k hk
    have lt : k < span m n N := Nat.lt_of_lt_of_le hk (Nat.le_add_right ..)
    rw [RowLayout.truncate, ite_eq_left lt, Function.comp_apply, cables, ite_eq_left hk]
    exact (hr k hk).eval
  · intro i hi j hj
    have lt : addr m n N i j < span m n N := Nat.add_lt_add_left (lane_bound hi hj) _
    have ge : ¬ addr m n N i j < inputs m n N := Nat.not_lt.mpr (Nat.le_add_right ..)
    obtain ⟨row, col⟩ := lane_unpack i hj
    rw [RowLayout.truncate, ite_eq_left lt, Function.comp_apply, cables, ite_eq_right ge,
      addr, Nat.add_sub_cancel_left, index, row, col]
    exact (hp i hi j hj).eval

theorem wired_total {e : Expr} (hr : Rep v b.env z d (inputs m n N) raw Expr.var)
    (hp : PanelWires v b.env z d b panel) (hd : e.depth ≤ h) :
    Spec v z (wired m n N h raw panel e) (slots h) (fun u =>
      ∃ ρ, Connected b ρ ∧ Bit v b.env (z+slots h) (d+h+1) u (.lit (e.eval ρ))) := by
  have hm := (RowLayout.clip_refs (span m n N) e).models (cables_rep hr hp)
  have hh : (Encoding.Circuit.clip (span m n N) e).depth ≤ h := by
    rw [Encoding.Circuit.clip_depth]
    exact hd
  apply (patch_spec hm hh).map
  intro u hu
  refine ⟨_, cables_connected hr hp, hu.lt, ?_, hu.depth⟩
  rw [hu.eval, RowLayout.clip_val, Expr.eval]

theorem wired_spec {e : Expr} {c : Bool} (hr : Rep v b.env z d (inputs m n N) raw Expr.var)
    (hp : PanelWires v b.env z d b panel) (hd : e.depth ≤ h)
    (he : ∀ ρ, Connected b ρ → e.eval ρ = c) :
    Spec v z (wired m n N h raw panel e) (slots h) (fun u =>
      Bit v b.env (z+slots h) (d+h+1) u (.lit c)) := by
  apply (wired_total hr hp hd).map
  rintro u ⟨ρ, hρ, hu⟩
  rwa [he ρ hρ] at hu

#print axioms wired_total
#print axioms wired_spec

end CCV.MixedProbe
