import CCV.Sharing.Arith

namespace CCV.Sharing
open Words

variable {v : Trace} {ρ : Env} {b d w ac : Nat} {ax ay src : Bus} {X x y : Word} {c : Expr}

def addCN (H w : Nat) := addN H w
def addCD (H : Nat) := addD H
def addCB (H w : Nat) (x y : Bus) (a : Nat) : Build Bus :=
  patches w (2*H+4) (addC H Expr.var (rhsPorts w) (.var (w+w))) (arithSrc w x y a)

def carryN (H _w : Nat) := slots (2*H+3)
def carryD (H : Nat) := 2*H+4
def carryB (H w : Nat) (x y : Bus) (a : Nat) : Build Nat :=
  patch (2*H+3) (carry H w Expr.var (rhsPorts w) (.var (w+w))) (arithSrc w x y a)

theorem addCB_spec (H : Nat) (hx : Rep v ρ b d w ax x) (hy : Rep v ρ b d w ay y)
    (hc : Bit v ρ b d ac c) :
    Spec v b (addCB H w ax ay ac) (addCN H w)
      (fun a => Rep v ρ (b+addCN H w) (d+addCD H) w a (addC H x y c)) := by
  obtain ⟨l,r⟩ := arithModels ac hx hy
  have hh : Shallow w (addC H Expr.var (rhsPorts w) (.var (w+w))) (2*H+4) := by
    simpa only [Nat.zero_add] using
      shallow_addC (c := .var (w+w)) H (lhsShallow w) (rhsShallow w) (Nat.le_refl 0)
  exact (l.addC H r (arithCtrl w ax ay hc)).emit hh

theorem carryB_spec (H : Nat) (hx : Rep v ρ b d w ax x) (hy : Rep v ρ b d w ay y)
    (hc : Bit v ρ b d ac c) :
    Spec v b (carryB H w ax ay ac) (carryN H w)
      (fun a => Bit v ρ (b+carryN H w) (d+carryD H) a (carry H w x y c)) := by
  obtain ⟨l,r⟩ := arithModels ac hx hy
  have hh : (carry H w Expr.var (rhsPorts w) (.var (w+w))).depth ≤ 2*H+3 := by
    simpa only [Nat.zero_add] using
      depth_carry (c := .var (w+w)) H (lhsShallow w) (rhsShallow w) (Nat.le_refl 0)
  exact patch_spec (l.carry H r (arithCtrl w ax ay hc)) hh

/-- Disjoint allocations, but the terminal carry reads only the original inputs. -/
def fullAddB (H w : Nat) (x y : Bus) (a : Nat) : Build (Bus × Nat) :=
  seqB (addCB H w x y a) fun s =>
  seqB (carryB H w x y a) fun t => pureB (s,t)

def fullAddN (H w : Nat) := addCN H w + carryN H w
def fullAddD (H : Nat) := addCD H

theorem fullAddB_size (H w : Nat) (x y : Bus) (a b : Nat) :
    (fullAddB H w x y a b).size = fullAddN H w := rfl

theorem fullAddB_spec (H : Nat) (hx : Rep v ρ b d w ax x) (hy : Rep v ρ b d w ay y)
    (hc : Bit v ρ b d ac c) :
    Spec v b (fullAddB H w ax ay ac) (fullAddN H w) (fun p =>
      Rep v ρ (b+fullAddN H w) (d+fullAddD H) w p.1 (addC H x y c) ∧
      Bit v ρ (b+fullAddN H w) (d+carryD H) p.2 (carry H w x y c)) := by
  rw [fullAddB, fullAddN, ← Nat.add_assoc b]
  refine Spec.seq (addCB_spec H hx hy hc) ?_
  intro s hs
  have hb := Nat.le_add_right b (addCN H w)
  refine Spec.seq (m := 0) (carryB_spec H (hx.mono hb (Nat.le_refl _))
    (hy.mono hb (Nat.le_refl _)) (hc.mono hb (Nat.le_refl _))) ?_
  intro t ht
  exact Spec.pure ⟨hs.mono (Nat.le_add_right _ _) (Nat.le_refl _),ht⟩

theorem WModels.flip (hx : WModels v ρ b d w src X x) :
    WModels v ρ b d w src (flipSign w X) (flipSign w x) := by
  intro i hi
  unfold flipSign
  split
  · exact .not (hx i hi)
  · exact hx i hi

def invN (w : Nat) := w * slots 1
def invD := 2
def invB (w : Nat) (x : Bus) : Build Bus := patches w 1 (invWord Expr.var) x

def flipN (w : Nat) := w * slots 1
def flipD := 2
def flipB (w : Nat) (x : Bus) : Build Bus := patches w 1 (flipSign w Expr.var) x

theorem invB_spec (hx : Rep v ρ b d w ax x) :
    Spec v b (invB w ax) (invN w)
      (fun a => Rep v ρ (b+invN w) (d+invD) w a (invWord x)) :=
  hx.asVars.inv.emit (shallow_invWord (lhsShallow w))

theorem flipB_spec (hx : Rep v ρ b d w ax x) :
    Spec v b (flipB w ax) (flipN w)
      (fun a => Rep v ρ (b+flipN w) (d+flipD) w a (flipSign w x)) :=
  hx.asVars.flip.emit (shallow_flipSign (lhsShallow w))

def ultN (H _w : Nat) := slots (2*H+5)
def ultD (H : Nat) := 2*H+6
def ultB (H w : Nat) (x y : Bus) : Build Nat :=
  patch (2*H+5) (ult H w Expr.var (rhsPorts w)) (arithSrc w x y 0)

def sleN (H _w : Nat) := slots (2*H+5)
def sleD (H : Nat) := 2*H+6
def sleB (H w : Nat) (x y : Bus) : Build Nat :=
  patch (2*H+5) (sle H w Expr.var (rhsPorts w)) (arithSrc w x y 0)

def sltN (H _w : Nat) := slots (2*H+6)
def sltD (H : Nat) := 2*H+7
def sltB (H w : Nat) (x y : Bus) : Build Nat :=
  patch (2*H+6) (slt H w Expr.var (rhsPorts w)) (arithSrc w x y 0)

theorem ultB_spec (H : Nat) (hx : Rep v ρ b d w ax x) (hy : Rep v ρ b d w ay y) :
    Spec v b (ultB H w ax ay) (ultN H w)
      (fun a => Bit v ρ (b+ultN H w) (d+ultD H) a (ult H w x y)) := by
  obtain ⟨l,r⟩ := arithModels 0 hx hy
  have hh : (ult H w Expr.var (rhsPorts w)).depth ≤ 2*H+5 := by
    simpa only [Nat.zero_add] using depth_ult H (lhsShallow w) (rhsShallow w)
  exact patch_spec (r.ule H l).not hh

theorem sleB_spec (H : Nat) (hx : Rep v ρ b d w ax x) (hy : Rep v ρ b d w ay y) :
    Spec v b (sleB H w ax ay) (sleN H w)
      (fun a => Bit v ρ (b+sleN H w) (d+sleD H) a (sle H w x y)) := by
  obtain ⟨l,r⟩ := arithModels 0 hx hy
  have hh : (sle H w Expr.var (rhsPorts w)).depth ≤ 2*H+5 := by
    simpa only [Nat.zero_add] using depth_sle H (lhsShallow w) (rhsShallow w)
  exact patch_spec (l.flip.ule H r.flip) hh

theorem sltB_spec (H : Nat) (hx : Rep v ρ b d w ax x) (hy : Rep v ρ b d w ay y) :
    Spec v b (sltB H w ax ay) (sltN H w)
      (fun a => Bit v ρ (b+sltN H w) (d+sltD H) a (slt H w x y)) := by
  obtain ⟨l,r⟩ := arithModels 0 hx hy
  have hh : (slt H w Expr.var (rhsPorts w)).depth ≤ 2*H+6 := by
    simpa only [Nat.zero_add] using depth_slt H (lhsShallow w) (rhsShallow w)
  exact patch_spec (r.flip.ule H l.flip).not hh

#print axioms addCB_spec
#print axioms carryB_spec
#print axioms fullAddB_spec
#print axioms invB_spec
#print axioms flipB_spec
#print axioms ultB_spec
#print axioms sleB_spec
#print axioms sltB_spec

end CCV.Sharing
