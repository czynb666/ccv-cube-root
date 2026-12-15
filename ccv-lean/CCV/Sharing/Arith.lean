import CCV.Sharing.ArithModels
import CCV.Sharing.Patch

namespace CCV.Sharing
open Words

variable {v : Trace} {ρ : Env} {b d w n ac : Nat} {ax ay : Bus} {x y : Word} {c : Expr}

theorem WModels.emit {src : Bus} {X : Word} {h : Nat}
    (hm : WModels v ρ b d w src X x) (hh : Shallow w X h) :
    Spec v b (patches w h X src) (w * slots h)
      (fun a => Rep v ρ (b+w*slots h) (d+h+1) w a x) := patches_spec hm hh

theorem addB_spec (H : Nat) (hx : Rep v ρ b d w ax x) (hy : Rep v ρ b d w ay y) :
    Spec v b (addB H w ax ay) (addN H w)
      (fun a => Rep v ρ (b+addN H w) (d+addD H) w a (add H x y)) := by
  obtain ⟨l,r⟩ := arithModels 0 hx hy
  have hh : Shallow w (add H Expr.var (rhsPorts w)) (2*H+4) := by
    simpa only [add, Nat.zero_add] using
      shallow_addC (c := .lit false) H (lhsShallow w) (rhsShallow w) (Nat.le_refl 0)
  exact (l.addC H r (.lit false)).emit hh

theorem subB_spec (H : Nat) (hx : Rep v ρ b d w ax x) (hy : Rep v ρ b d w ay y) :
    Spec v b (subB H w ax ay) (subN H w)
      (fun a => Rep v ρ (b+subN H w) (d+subD H) w a (sub H x y)) := by
  obtain ⟨l,r⟩ := arithModels 0 hx hy
  have hh : Shallow w (sub H Expr.var (rhsPorts w)) (2*H+5) := by
    simpa only [Nat.zero_add] using shallow_sub H (lhsShallow w) (rhsShallow w)
  exact (l.addC H r.inv (.lit true)).emit hh

theorem uleB_spec (H : Nat) (hx : Rep v ρ b d w ax x) (hy : Rep v ρ b d w ay y) :
    Spec v b (uleB H w ax ay) (uleN H w)
      (fun a => Bit v ρ (b+uleN H w) (d+uleD H) a (ule H w x y)) := by
  obtain ⟨l,r⟩ := arithModels 0 hx hy
  have hh : (ule H w Expr.var (rhsPorts w)).depth ≤ 2*H+4 := by
    simpa only [Nat.zero_add] using depth_ule H (lhsShallow w) (rhsShallow w)
  exact patch_spec (l.ule H r) hh

theorem chooseB_spec (hc : Bit v ρ b d ac c) (hx : Rep v ρ b d w ax x)
    (hy : Rep v ρ b d w ay y) :
    Spec v b (chooseB w ac ax ay) (chooseN w)
      (fun a => Rep v ρ (b+chooseN w) (d+chooseD) w a (Wire.choose c x y)) := by
  obtain ⟨l,r⟩ := arithModels ac hx hy
  exact (l.choose (arithCtrl w ax ay hc) r).emit
    (Wire.choose_depth (c := .var (w+w)) (Nat.le_refl 0) (lhsShallow w) (rhsShallow w))

theorem unitB_spec (w j : Nat) :
    Spec v b (unitB w j) (unitN w)
      (fun a => Rep v ρ (b+unitN w) (d+unitD) w a (Wire.unitAt j)) := by
  have hm : WModels v ρ b d w (fun _ => 0) (Wire.unitAt j) (Wire.unitAt j) :=
    fun _ _ => .lit _
  exact hm.emit (Wire.unit_depth (d := 0) j)

theorem lowB_spec (w : Nat) (hx : Rep v ρ b d n ax x) :
    Spec v b (lowB w n ax) (lowN w)
      (fun a => Rep v ρ (b+lowN w) (d+lowD) w a (Wire.low n x)) :=
  (hx.asVars.low w).emit (Wire.low_depth w (lhsShallow n))

theorem dropB_spec (k : Nat) (hx : Rep v ρ b d w ax x) :
    Spec v b (dropB w k ax) (dropN w)
      (fun a => Rep v ρ (b+dropN w) (d+dropD) w a (Wire.drop w k x)) :=
  (hx.asVars.drop k).emit (Wire.drop_depth k (lhsShallow w))

theorem zeroB_spec (w : Nat) :
    Spec v b (zeroB w) (zeroN w)
      (fun a => Rep v ρ (b+zeroN w) (d+zeroD) w a (fun _ => .lit false)) := by
  have hm : WModels v ρ b d w (fun _ => 0) (fun _ => .lit false) (fun _ => .lit false) :=
    fun _ _ => .lit false
  exact hm.emit (h := 0) (fun _ _ => Nat.le_refl 0)

theorem pushB_spec (k : Nat) (hx : Rep v ρ b d w ax x) :
    Spec v b (pushB w k ax) (pushN w)
      (fun a => Rep v ρ (b+pushN w) (d+pushD) w a (Wire.push k x)) :=
  (hx.asVars.push k).emit (Wire.push_depth k (lhsShallow w))

#print axioms addB_spec
#print axioms subB_spec
#print axioms uleB_spec
#print axioms chooseB_spec
#print axioms unitB_spec
#print axioms lowB_spec
#print axioms dropB_spec
#print axioms zeroB_spec
#print axioms pushB_spec

end CCV.Sharing
