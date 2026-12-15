import CCV.Words.ScheduleOps
import CCV.Words.ProductsPow
import CCV.Words.ProductsSigned
import CCV.Words.Shift

namespace CCV.Words.Schedule

open Wire
variable {r : Bank} {w k n : Nat} {x y : Nat → Word}

theorem makeDot (H k : Nat) (hx : ∀ i, i < n → Ready w (x i) r)
    (hy : ∀ i, i < n → Ready w (y i) r) :
    Build r (slots k (mulSize H (2*w)) (addSize H (2*w+k)))
      (Ready (2*w+k) (dotWord (add H) H k w n x y)) := by
  unfold dotWord sumWide sumTree
  refine wordTree_build (fun _ _ => True.intro) (makeAdd H) (fun s hs i hi => ?_)
  exact (makeMul H (2*w) ((hx i hi).keep hs) ((hy i hi).keep hs)).map
    fun _ _ hp => hp.low _

theorem Ready.sign {x : Word} (hx : Ready w x r) (u : Nat) : Ready u (signPad w x) r := by
  intro i _
  unfold signPad
  split
  · exact True.intro
  · exact hx _ (by omega)

theorem makeSignedDot (H k : Nat) (hx : ∀ i, i < n → Ready w (x i) r)
    (hy : ∀ i, i < n → Ready w (y i) r) :
    Build r (slots k (mulSize H (2*w)) (addSize H (2*w+k)))
      (Ready (2*w+k) (sDotWord H k w n x y)) := by
  unfold sDotWord sSumWide sumTree
  refine wordTree_build (fun _ _ => True.intro) (makeAdd H) (fun s hs i hi => ?_)
  exact (makeMul H (2*w) (((hx i hi).keep hs).sign (2*w)) (((hy i hi).keep hs).sign (2*w))).map
    fun _ _ hp => hp.sign _

theorem makeProduct (H k u : Nat) (hx : ∀ i, i < n → Ready w (x i) r) :
    Build r (slots k 0 (mulSize H u)) (Ready u (prodWide (add H) H k u w n x)) := by
  unfold prodWide prodTree
  refine wordTree_build (unit_ready 0) (makeMul H u) (fun s hs i hi => ?_)
  exact Build.done (((hx i hi).keep hs).low _)

theorem makeScale (j : Nat) (b : Bool) :
    Build r (slots (scaleHeight j) 0 (mulSize (scaleHeight j) (4*j+1)))
      (Ready (4*j+1) (scalePower j b)) := by
  unfold scalePower
  apply makeProduct
  intro _ _ i _
  change Has (if i = 0 then Expr.lit b else unitAt 3 i) r
  split <;> exact True.intro

theorem makeBarrel {a b : Word} {op : Nat → Word → Word}
    (hop : ∀ {r x}, Ready w x r → ∀ j, Ready w (op j x) r)
    (ha : Ready w a r) (hb : Ready k b r) :
    Build r (k*(w*4)) (Ready w (barrel op a b k)) := by
  induction k with
  | zero => exact Build.done ha
  | succ k ih =>
    rw [Nat.succ_mul]
    refine (ih (hb.take (Nat.le_succ k))).bind fun _ hs hz => ?_
    exact mux ((hb k (Nat.lt_succ_self k)).keep hs) (hop hz _) hz

theorem makeRight {a b : Word} (ha : Ready w a r) (hb : Ready k b r) :
    Build r (k*(w*4)) (Ready w (barrel (drop w) a b k)) :=
  makeBarrel (fun hx => hx.drop) ha hb

theorem makeLeft {a b : Word} (ha : Ready w a r) (hb : Ready k b r) :
    Build r (k*(w*4)) (Ready w (barrel push a b k)) := by
  refine makeBarrel (fun hx j i hi => ?_) ha hb
  unfold push
  split
  · exact hx _ (by omega)
  · exact True.intro

#print axioms makeSignedDot
#print axioms makeScale
#print axioms makeBarrel

end CCV.Words.Schedule
