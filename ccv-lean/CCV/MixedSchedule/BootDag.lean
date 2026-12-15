import CCV.MixedSchedule.BootExpr
import CCV.Sharing.GridEnd

namespace CCV.MixedSchedule.Boot

open Words Sharing

/-- One sign patch and two banks of bit patches feed a shared arithmetic DAG. -/
def laneB (w p h : Nat) (x : Bits.Signed) (y : Word) : Build Bus :=
  seqB (patch h x.sign id) fun s =>
  seqB (patches w h x.mag id) fun a =>
  seqB (patches w h y id) fun b =>
  seqB (unitB w p) fun g =>
  seqB (gridB w (s,a) b g) (packB (2*w))

def laneN (w h : Nat) :=
  slots h + (w*slots h + (w*slots h + (unitN w + (gridN w + packN (2*w)))))

def laneD (w h : Nat) := h+1 + gridD w + packD (2*w)

theorem laneD_le (w h : Nat) : laneD w h ≤ h+1 + 620 * Bits.rounds (2*w+1)^3 := by
  have := gridTwosD_cubic w
  unfold gridTwosD at this
  unfold laneD
  omega

theorem laneN_poly {w h : Nat → Nat} (hw : Poly w) (hh : Sharing.Short h) :
    Poly (fun l => laneN (w l) (h l)) := by
  have hg : Poly (fun l => gridN (w l) + packN (2*w l)) :=
    hw.gridCost.of_le (fun _ => Nat.le_add_left ..)
  have hs := hw.mul hh.slots
  exact hh.slots.add (hs.add (hs.add ((hw.mul (Poly.const (slots 0))).add hg)))

variable {v : Trace} {ρ : Env} {b w h : Nat}

theorem lane_spec (p : Nat) {x : Bits.Signed} {y : Word}
    (hs : Models v ρ b 0 id x.sign x.sign)
    (hx : ∀ k, k < w → Models v ρ b 0 id (x.mag k) (x.mag k))
    (hy : ∀ k, k < w → Models v ρ b 0 id (y k) (y k))
    (dx : Bits.Signed.Bounded w x h) (dy : Shallow w y h) :
    Spec v b (laneB w p h x y) (laneN w h) (fun u =>
      Rep v ρ (b+laneN w h) (laneD w h) w u (quantize w p x y)) := by
  unfold laneB laneN
  refine Spec.seq (patch_spec hs dx.1) ?_
  intro s hsign
  refine Spec.seq (patches_spec (fun k hk => (hx k hk).mono (Nat.le_add_right _ _) (Nat.le_refl _)) dx.2) ?_
  intro a ha
  refine Spec.seq (patches_spec (fun k hk => (hy k hk).mono (by omega) (Nat.le_refl _)) dy) ?_
  intro c hc
  refine Spec.seq (unitB_spec (ρ := ρ) (d := 0) w p) ?_
  intro g hg
  let top := b + slots h + w*slots h + w*slots h + unitN w
  have ma : SRep v ρ top (h+1) w (s,a) x :=
    ⟨hsign.mono (by unfold top; omega) (by omega), ha.mono (by unfold top; omega) (by omega)⟩
  have mb : Rep v ρ top (h+1) w c y := hc.mono (Nat.le_add_right _ _) (by omega)
  have mg : Rep v ρ top (h+1) w g (Wire.unitAt p) :=
    hg.mono (Nat.le_refl _) (by unfold unitD; omega)
  refine Spec.seq (gridB_spec ma mb mg) ?_
  intro z hz
  apply (packB_spec hz).map
  exact fun _ hu => (hu.take (by omega)).mono (by omega) (Nat.le_refl _)

open MixedInput (inputs)

variable {m P a : Nat} (hn : 3 ≤ a+1)

def cost (m P N : Nat) := laneN (width P N) (fieldDepth m P N)
def depth (m P N : Nat) := laneD (width P N) (fieldDepth m P N)

def coordinateB (m : Nat) (i : Fin (pad P)) (c : Fin (a+1)) : Build Bus :=
  laneB (width P (a+1)) (bits P (a+1)) (fieldDepth m P (a+1))
    (numerator hn m i c) (denominator hn m i c)

theorem coordinate_spec (i : Fin (pad P)) (c : Fin (a+1))
    (hi : Rep v ρ (inputs m P (a+1)) 0 (inputs m P (a+1)) id Expr.var)
    (hb : inputs m P (a+1) ≤ b) :
    Spec v b (coordinateB hn m i c) (cost m P (a+1)) (fun u =>
      Rep v ρ (b+cost m P (a+1)) (depth m P (a+1)) (width P (a+1)) u (expr hn m i c)) := by
  have hm (f : Test a) : Models v ρ b 0 id (field hn m i f) (field hn m i f) := by
    rw [field, MixedInput.isolate]
    exact (Encoding.Circuit.clip_models hi _).mono hb (Nat.le_refl _)
  apply lane_spec
  · exact hm (fun v => decide ((raw v c).num < 0))
  · exact fun k _ => hm (fun v => Encoding.Extra.digit (raw v c).num.natAbs k)
  · exact fun k _ => hm (fun v => Encoding.Extra.digit (raw v c).den k)
  · exact ⟨field_depth hn m i _, fun _ _ => field_depth hn m i _⟩
  · exact fun _ _ => field_depth hn m i _

#print axioms laneD_le
#print axioms laneN_poly
#print axioms lane_spec
#print axioms coordinate_spec

end CCV.MixedSchedule.Boot
