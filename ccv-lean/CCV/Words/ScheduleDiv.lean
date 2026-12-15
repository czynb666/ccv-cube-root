import CCV.Words.ScheduleOps
import CCV.Words.Grid

namespace CCV.Words.Schedule

open Wire Bits
variable {r : Bank} {W t H k : Nat} {x y q z : Word}

def doubleSize (H t : Nat) := mulSize H t + (addSize H t + mulSize H t)

theorem makeLadder (H s k : Nat) (hz : Ready t z r) :
    Build r (k * doubleSize H t) (fun u => Ready t (ladder H t s z k).1 u ∧
      Ready t (ladder H t s z k).2 u) := by
  induction k with
  | zero => exact Build.done ⟨hz, unit_ready _⟩
  | succ k ih =>
    rw [Nat.succ_mul, doubleSize]
    refine ih.bind fun _ _ hp => ?_
    refine (makeMul H t hp.1 hp.1).bind fun _ h₁ hsquare => ?_
    refine (makeAdd H (unit_ready (s*2^k)) (hp.1.keep h₁)).bind fun _ h₂ hsum => ?_
    exact (makeMul H t hsum (hp.2.keep (h₁.trans h₂))).map
      fun _ h₃ hprod => ⟨hsquare.keep (h₂.trans h₃), hprod⟩

def approxSize (H t k : Nat) := (t + addSize H t) + (k * doubleSize H t + mulSize H t)

theorem makeApprox (H s k : Nat) (hx : Ready t x r) (hy : Ready t y r) :
    Build r (approxSize H t k) (Ready t (approx H t s k x y)) := by
  refine (makeSub H (unit_ready s) hy).bind fun _ h₁ hz => ?_
  refine (makeLadder H s k hz).bind fun _ h₂ hp => ?_
  exact (makeMul H t (hx.keep (h₁.trans h₂)) hp.2).map fun _ _ hm => hm.drop (s*2^k)

def repairSize (H t : Nat) := addSize H t + (mulSize H t + ((t + carrySize H) + t*4))

theorem makeRepair (H : Nat) (hx : Ready t x r) (hy : Ready t y r) (hq : Ready t q r) :
    Build r (repairSize H t) (Ready t (repair H t x y q)) := by
  refine (makeAdd H hq (unit_ready 0)).bind fun _ h₁ hi => ?_
  refine (makeMul H t hi (hy.keep h₁)).bind fun _ h₂ hm => ?_
  refine (makeLe H hm (hx.keep (h₁.trans h₂))).bind fun _ h₃ hc => ?_
  exact mux hc (hi.keep (h₂.trans h₃)) (hq.keep (h₁.trans (h₂.trans h₃)))

theorem makeFixed (H s k : Nat) (hx : Ready t x r) (hy : Ready t y r) :
    Build r (approxSize H t k + repairSize H t) (Ready t (fixed H t s k x y)) :=
  (makeApprox H s k hx hy).bind fun _ hs hq => makeRepair H (hx.keep hs) (hy.keep hs) hq

theorem makeThreshold (H W j : Nat) (hy : Ready t y r) :
    Build r (t + carrySize H) (Has (threshold H t W y j)) := by
  unfold threshold
  split
  · exact makeLe H (unit_ready j) hy
  · exact Build.done True.intro

def divisorSize (H t : Nat) := (t + carrySize H) + ((t + carrySize H) + (2 + t*4))

theorem makeDivisor (H W j : Nat) (hy : Ready t y r) :
    Build r (divisorSize H t) (Ready t (divisor H t W y j)) := by
  refine (makeThreshold H W j hy).bind fun _ h₁ he => ?_
  refine (makeThreshold H W (j+1) (hy.keep h₁)).bind fun _ h₂ hf => ?_
  rw [show 2 + t*4 = 1 + (1 + t*4) by omega]
  refine (bnot hf).bind fun _ h₃ hn => ?_
  refine (band (he.keep (h₂.trans h₃)) hn).bind fun _ h₄ hc => ?_
  exact mux hc (hy.keep (h₁.trans (h₂.trans (h₃.trans h₄)))) (unit_ready j)

def branchSize (H t k : Nat) := divisorSize H t + (approxSize H t k + repairSize H t)

theorem makeBranch (j : Nat) (hx : Ready (divBits W) x r) (hy : Ready (divBits W) y r) :
    Build r (branchSize (height W) (divBits W) (rounds W)) (Ready (divBits W) (branch W x y j)) := by
  unfold branch
  split
  · refine (makeDivisor (height W) W j hy).bind fun _ hs hd => ?_
    exact makeFixed (height W) (j+1) (rounds W) (hx.keep hs) hd
  · exact Build.done (fun _ _ => True.intro)

def selectSize (H t : Nat) := (t + carrySize H) + t*4

theorem makePick (hx : Ready (divBits W) x r) (hy : Ready (divBits W) y r) (k lo : Nat) :
    Build r (slots k (branchSize (height W) (divBits W) (rounds W))
      (selectSize (height W) (divBits W))) (Ready (divBits W)
        (pick (threshold (height W) (divBits W) W y) (branch W x y) k lo)) := by
  induction k generalizing r lo with
  | zero => rw [slots_zero]; exact makeBranch lo hx hy
  | succ k ih =>
    rw [slots_succ, pick]
    refine (ih hx hy (lo + 2^k)).bind fun _ h₁ hi => ?_
    refine (ih (hx.keep h₁) (hy.keep h₁) lo).bind fun _ h₂ hl => ?_
    refine (makeThreshold (height W) W (lo+2^k) (hy.keep (h₁.trans h₂))).bind fun _ h₃ hc => ?_
    exact mux hc (hi.keep (h₂.trans h₃)) (hl.keep h₃)

def divideSize (W : Nat) := slots (rounds W) (branchSize (height W) (divBits W) (rounds W))
  (selectSize (height W) (divBits W))

theorem makeDivideFull (hx : Ready W x r) (hy : Ready W y r) :
    Build r (divideSize W) (Ready (divBits W) (divide W x y)) :=
  makePick (hx.low (divBits W)) (hy.low (divBits W)) (rounds W) 0

theorem makeDivide (hx : Ready W x r) (hy : Ready W y r) :
    Build r (divideSize W) (Ready W (divide W x y)) :=
  (makeDivideFull hx hy).map fun _ _ h => h.take (by have := divBits_gt W; omega)

#print axioms makeLadder
#print axioms makeDivide

end CCV.Words.Schedule
