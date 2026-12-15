import CCV.Sharing.ArithDefs

namespace CCV.Sharing
open Words

variable {v : Trace} {ρ : Env} {b d w : Nat} {src ax ay : Bus}
  {X Y x y : Word} {C c : Expr}

/-- Only the observed part of a bus must supply ports for the template. -/
def WModels (v : Trace) (ρ : Env) (b d w : Nat) (src : Bus) (X x : Word) : Prop :=
  ∀ i, i < w → Models v ρ b d src (X i) (x i)

theorem arithModels (a : Nat) (hx : Rep v ρ b d w ax x) (hy : Rep v ρ b d w ay y) :
    WModels v ρ b d w (arithSrc w ax ay a) Expr.var x ∧
    WModels v ρ b d w (arithSrc w ax ay a) (rhsPorts w) y := by
  constructor
  · intro i hi
    apply Models.var
    simpa only [arithSrc, ite_eq_left hi] using hx i hi
  · intro i hi
    apply Models.var
    simpa only [arithSrc, ite_eq_right (by omega : ¬ w+i < w), ite_eq_left (by omega : w+i < w+w),
      Nat.add_sub_cancel_left] using hy i hi

theorem arithCtrl {a : Nat} (w : Nat) (ax ay : Bus) (hc : Bit v ρ b d a c) :
    Models v ρ b d (arithSrc w ax ay a) (.var (w+w)) c := by
  apply Models.var
  simpa [arithSrc, show ¬ w+w < w by omega] using hc

theorem WModels.take (hx : WModels v ρ b d w src X x) {n : Nat} (hn : n ≤ w) :
    WModels v ρ b d n src X x := fun i hi => hx i (Nat.lt_of_lt_of_le hi hn)

theorem WModels.inv (hx : WModels v ρ b d w src X x) :
    WModels v ρ b d w src (invWord X) (invWord x) := fun i hi => .not (hx i hi)

theorem WModels.tree (hx : WModels v ρ b d w src X x) (hy : WModels v ρ b d w src Y y)
    (H start : Nat) :
    Models v ρ b d src (CarryMap.tree X Y w H start).g (CarryMap.tree x y w H start).g ∧
    Models v ρ b d src (CarryMap.tree X Y w H start).p (CarryMap.tree x y w H start).p := by
  induction H generalizing start with
  | zero =>
    simp only [CarryMap.tree]
    split
    next hi => exact ⟨.and (hx _ hi) (hy _ hi), .xor (hx _ hi) (hy _ hi)⟩
    next => exact ⟨.lit false, .lit true⟩
  | succ H ih =>
    obtain ⟨gl, pl⟩ := ih start
    obtain ⟨gh, ph⟩ := ih (start + 2^H)
    simp only [CarryMap.tree, CarryMap.join]
    exact ⟨.or gh (.and ph gl), .and ph pl⟩

theorem WModels.carry (H : Nat) (hx : WModels v ρ b d w src X x)
    (hy : WModels v ρ b d w src Y y) (hc : Models v ρ b d src C c) :
    Models v ρ b d src (Words.carry H w X Y C) (Words.carry H w x y c) := by
  obtain ⟨hg, hp⟩ := hx.tree hy H 0
  exact .or hg (.and hp hc)

theorem WModels.addC (H : Nat) (hx : WModels v ρ b d w src X x)
    (hy : WModels v ρ b d w src Y y) (hc : Models v ρ b d src C c) :
    WModels v ρ b d w src (Words.addC H X Y C) (Words.addC H x y c) := by
  intro i hi
  have h := Nat.le_of_lt hi
  exact .xor (.xor (hx i hi) (hy i hi)) ((hx.take h).carry H (hy.take h) hc)

theorem WModels.ule (H : Nat) (hx : WModels v ρ b d w src X x)
    (hy : WModels v ρ b d w src Y y) :
    Models v ρ b d src (Words.ule H w X Y) (Words.ule H w x y) :=
  hy.carry H hx.inv (.lit true)

theorem WModels.choose (hc : Models v ρ b d src C c) (hx : WModels v ρ b d w src X x)
    (hy : WModels v ρ b d w src Y y) :
    WModels v ρ b d w src (Wire.choose C X Y) (Wire.choose c x y) :=
  fun i hi => .or (.and hc (hx i hi)) (.and (.not hc) (hy i hi))

theorem WModels.low (n : Nat) (hx : WModels v ρ b d w src X x) :
    WModels v ρ b d n src (Wire.low w X) (Wire.low w x) := by
  intro i _
  unfold Wire.low
  split
  · exact hx _ ‹_›
  · exact .lit false

theorem WModels.drop (k : Nat) (hx : WModels v ρ b d w src X x) :
    WModels v ρ b d w src (Wire.drop w k X) (Wire.drop w k x) :=
  fun i _ => hx.low (k+i+1) (k+i) (Nat.lt_succ_self _)

theorem WModels.push (k : Nat) (hx : WModels v ρ b d w src X x) :
    WModels v ρ b d w src (Wire.push k X) (Wire.push k x) := by
  intro i hi
  unfold Wire.push
  split
  · exact hx _ (by omega)
  · exact .lit false

theorem Rep.asVars (hx : Rep v ρ b d w ax x) : WModels v ρ b d w ax Expr.var x :=
  fun i hi => .var (hx i hi)

theorem lhsShallow (w : Nat) : Shallow w Expr.var 0 := fun _ _ => Nat.le_refl _
theorem rhsShallow (w : Nat) : Shallow w (rhsPorts w) 0 := fun _ _ => Nat.le_refl _

#print axioms arithModels
#print axioms WModels.tree
#print axioms WModels.addC
#print axioms WModels.ule

end CCV.Sharing
