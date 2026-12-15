import CCV.MixedBoot.Base
import CCV.Sharing.TreeWide

namespace CCV.MixedBoot

open Sharing Words MixedSchedule

variable {v : Trace} {ρ : Env} {z d s h n : Nat} {src ax ay : Bus} {x y : Word}

/-- Both literals have depth zero. At short width zero even the sign aliases zero. -/
theorem back_spec (w p : Nat) (hx : Rep v ρ z d s ax x) (hy : Rep v ρ z d s ay y) :
    Spec v z (backB s w p ax ay) (backN w) fun r =>
      Rep v ρ (z+backN w) (d+gridTwosD w) (2*w+1) r (quant s w p x y) := by
  rw [backB, backN, ← Nat.add_assoc z, ← Nat.add_assoc (z+1)]
  refine Spec.seq (treeLitB_spec (ρ := ρ) false) ?_
  intro lo hlo
  refine Spec.seq (treeLitB_spec (ρ := ρ) true) ?_
  intro hi hhi
  have h0 := hlo.mono (Nat.le_succ (z+1)) (Nat.zero_le d)
  have h1 := hhi.mono (Nat.le_refl _) (Nat.zero_le d)
  have hs : Rep v ρ (z+2) d w (signWire s lo ax) (signPad s x) := by
    intro j _
    unfold signWire signPad
    split
    · exact h0
    · exact (hx _ (by omega)).mono (Nat.le_add_right z 2) (Nat.le_refl d)
  exact gridTwosB_spec hs (treeLow_rep w h0 (hy.mono (Nat.le_add_right z 2) (Nat.le_refl d)))
    (treeUnit_rep w p h0 h1)

/-- The second patch bank reads the original bus at its original depth. -/
theorem lane_spec (w p : Nat) (hr : Rep v ρ z d n src Expr.var)
    (rx : ∀ i, i < s → Refs n (x i)) (ry : ∀ i, i < s → Refs n (y i))
    (dx : Shallow s x h) (dy : Shallow s y h) :
    Spec v z (laneB s w p h src x y) (laneN s w h) fun r =>
      Rep v ρ (z+laneN s w h) (d+laneD w h) (2*w+1) r (quant s w p x y) := by
  rw [laneB, laneN, ← Nat.add_assoc z, ← Nat.add_assoc (z+s*slots h),
    laneD, ← Nat.add_assoc d, ← Nat.add_assoc d]
  refine Spec.seq (patches_spec (fun i hi => (rx i hi).models hr) dx) ?_
  intro u hu
  have hr' := hr.mono (Nat.le_add_right z (s*slots h)) (Nat.le_refl d)
  refine Spec.seq (patches_spec (fun i hi => (ry i hi).models hr') dy) ?_
  intro t ht
  exact back_spec w p (hu.mono (Nat.le_add_right _ _) (Nat.le_refl _)) ht

variable {m P a : Nat} (hn : 3 ≤ a+1)

theorem coord_spec (hx : Rep v ρ z d (MixedInput.inputs m P (a+1)) src Expr.var) (k : Nat) :
    Spec v z (coordB hn m P src k) (stride m P (a+1)) fun r =>
      Rep v ρ (z+stride m P (a+1)) (d+laneD (width P (a+1)) (Boot.fieldDepth m P (a+1)))
        (2*width P (a+1)+1) r (formula hn m (part P a k).1 (part P a k).2) := by
  let i := (part P a k).1
  have hr (f : Boot.Test a) : Refs (MixedInput.inputs m P (a+1)) (Boot.field hn m i f) :=
    RowLayout.clip_refs _ _
  apply lane_spec _ _ hx
  · exact fun _ _ => hr _
  · exact fun _ _ => hr _
  · exact fun _ _ => Boot.field_depth hn m i _
  · exact fun _ _ => Boot.field_depth hn m i _

#print axioms back_spec
#print axioms lane_spec
#print axioms coord_spec

end CCV.MixedBoot
