import CCV.DivCursor.Ladder
import CCV.DivCursor.Lead
import CCV.DivCursor.Repair
import CCV.DivCursor.Shape

namespace CCV.DivCursor
open BuildCursor StageCursor
open Words (divBits)
open Words.Bits (height rounds)

variable (a : Alu) {z i H k : Nat} {h K : E}

def approx (h t s K : E) (x y : Wire) : Plan Wire :=
  chain (a.unit t s) fun u =>
  chain (a.sub h t u y) fun diff =>
  chain (ladder a h t s K diff) fun pair =>
  chain (a.times h t x pair.2) fun prod =>
  a.drop t (s*K) prod

theorem approx_models (t s : E) {x X y Y} (hh : val z i h = 2^H)
    (hK : val z i K = 2^k) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (approx a h t s K x y)
      (Sharing.approxB H (val z i t) (val z i s) k X Y) := by
  unfold approx Sharing.approxB
  refine (a.unit_models t s).chain fun _ _ hu => ?_
  refine (a.sub_models t hh hu hy).chain fun _ _ hd => ?_
  refine (ladder_models a t s hh hK hd).chain fun _ _ hp => ?_
  refine (a.times_models t hh hx hp.2).chain fun _ _ hm => ?_
  rw [← hK]
  exact a.drop_models t (s*K) hm

def fixed (h t s K : E) (x y : Wire) : Plan Wire :=
  chain (approx a h t s K x y) (repair a h t x y)

theorem fixed_models (t s : E) {x X y Y} (hh : val z i h = 2^H)
    (hK : val z i K = 2^k) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (fixed a h t s K x y)
      (Sharing.fixedB H (val z i t) (val z i s) k X Y) := by
  unfold fixed Sharing.fixedB
  exact (approx_models a t s hh hK hx hy).chain fun _ _ hq => repair_models a t hh hx hy hq

def branch (h t K : E) (x y : Wire) (units : Cols) (test : Wire) (j : E) : Plan Wire :=
  chain (active (read test j) (read test (j+1))) fun c =>
  chain (a.choose t c y (units j)) fun divisor =>
  fixed a h t (j+1) K x divisor

theorem branch_models (t j : E) {x X y Y u U test Test} (hh : val z i h = 2^H)
    (hK : val z i K = 2^k) (hx : BusOK z i x X) (hy : BusOK z i y Y)
    (hu : ColsOK z i u U) (ht : BusOK z i test Test) :
    Models z i (BusOK z i) (branch a h t K x y u test j)
      (Sharing.divBranchB H (val z i t) k X Y U Test (val z i j)) := by
  unfold branch Sharing.divBranchB
  have ha := active_models (z := z) (i := i) (read test j) (read test (j+1))
  rw [ht.read, ht.read] at ha
  refine ha.chain fun _ _ hc => ?_
  refine (choose_pin_models a t hc hy (hu j)).chain fun _ _ hd => ?_
  exact fixed_models a t (j+1) hh hK hx hd

def branches (w : E) (x y : Wire) (u : Cols) (test : Wire) : Plan Cols :=
  tabulate w (branchWidth w) (branch a (heightSpan w) (workBits w) (roundSpan w) x y u test)

theorem branches_models (w : E) {x X y Y u U test Test}
    (hx : BusOK z i x X) (hy : BusOK z i y Y) (hu : ColsOK z i u U) (ht : BusOK z i test Test) :
    Models z i (ColsOK z i) (branches a w x y u test)
      (Sharing.parB (val z i w)
        (Sharing.divBranchN (height (val z i w)) (divBits (val z i w)) (rounds (val z i w)))
        (Sharing.divBranchB (height (val z i w)) (divBits (val z i w)) (rounds (val z i w))
          X Y U Test)) := by
  rw [← val_branchWidth (z := z) (i := i) w]
  unfold branches
  refine tabulate_models (fun j => ?_) (fun j _ b => ?_)
  · exact branch_models a (workBits w) j (val_heightSpan w) (val_roundSpan w) hx hy hu ht
  · rw [Sharing.divBranchB_size, val_branchWidth]

#print axioms approx_models
#print axioms fixed_models
#print axioms branch_models
#print axioms branches_models

end CCV.DivCursor
