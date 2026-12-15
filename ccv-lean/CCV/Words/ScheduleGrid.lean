import CCV.Words.ScheduleDiv
import CCV.Words.Twos

namespace CCV.Words.Schedule

open Wire Bits
variable {r : Bank} {W t : Nat} {x y q b g : Word} {a : Signed}

def adjustSize (H t : Nat) := mulSize H t + ((t + addSize H t) +
  (addSize H t + ((t + carrySize H) + (addSize H t + t*4))))

theorem makeAdjust (H : Nat) (hx : Ready t x r) (hy : Ready t y r) (hq : Ready t q r) :
    Build r (adjustSize H t) (Ready t (adjust H t x y q)) := by
  refine (makeMul H t hq hy).bind fun _ h₁ hm => ?_
  refine (makeSub H (hx.keep h₁) hm).bind fun _ h₂ hr => ?_
  refine (makeAdd H hr hr).bind fun _ h₃ hd => ?_
  have hs := h₁.trans (h₂.trans h₃)
  refine (makeLe H (hy.keep hs) hd).bind fun _ h₄ hc => ?_
  have hq' := hq.keep (hs.trans h₄)
  refine (makeAdd H hq' (unit_ready 0)).bind fun _ h₅ hi => ?_
  exact mux (hc.keep h₅) hi (hq'.keep h₅)

def nearestSize (W : Nat) := divideSize W + adjustSize (height W) (divBits W)

theorem makeNearest (hx : Ready W x r) (hy : Ready W y r) :
    Build r (nearestSize W) (Ready W (nearest W x y)) := by
  refine (makeDivideFull hx hy).bind fun _ hs hq => ?_
  exact (makeAdjust (height W) ((hx.keep hs).low _) ((hy.keep hs).low _) hq).map
    fun _ _ h => h.take (by have := divBits_gt W; omega)

def Live (W : Nat) (a : Signed) (r : Bank) := Has a.sign r ∧ Ready W a.mag r

def gridSize (W : Nat) := mulSize (rounds (2*W)) (2*W) + nearestSize (2*W)

theorem makeGrid (ha : Live W a r) (hb : Ready W b r) (hg : Ready W g r) :
    Build r (gridSize W) (Live (2*W) (grid W a b g)) := by
  refine (makeMul (rounds (2*W)) (2*W) ha.2 hg).bind fun _ hs hm => ?_
  exact (makeNearest hm ((hb.keep hs).low _)).map fun _ hu hout =>
    ⟨ha.1.keep (hs.trans hu), hout⟩

def conversion (w : Nat) := (w + addSize (rounds w) w) + w*4

theorem makeUnpack (hx : Ready W x r) : Build r (conversion W) (Live W (unpack W x)) := by
  cases W with
  | zero => exact Build.done ⟨True.intro, hx⟩
  | succ k =>
    have hc := hx k (Nat.lt_succ_self k)
    refine (makeSub (rounds (k+1)) (unit_ready (k+1)) hx).bind fun _ hs hm => ?_
    exact (mux (hc.keep hs) hm (hx.keep hs)).map fun _ hu he => ⟨hc.keep (hs.trans hu), he⟩

theorem makePack (ha : Live W a r) :
    Build r (conversion (W+1)) (Ready (W+1) (pack W a)) := by
  have hx := ha.2.low (W+1)
  refine (makeSub (rounds (W+1)) (unit_ready (W+1)) hx).bind fun _ hs hm => ?_
  exact mux (ha.1.keep hs) hm (hx.keep hs)

theorem makeGridTwos (hx : Ready W x r) (hb : Ready W b r) (hg : Ready W g r) :
    Build r (conversion W + (gridSize W + conversion (2*W+1)))
      (Ready (2*W+1) (gridTwos W x b g)) := by
  refine (makeUnpack hx).bind fun _ hs hu => ?_
  refine (makeGrid hu (hb.keep hs) (hg.keep hs)).bind fun _ _ hr => ?_
  exact makePack hr

#print axioms makeGrid
#print axioms makeGridTwos

end CCV.Words.Schedule
