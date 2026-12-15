import CCV.ScaleCursor.Shape

namespace CCV.ScaleCursor
open BuildCursor StageCursor

variable {z i : Nat} {x f c : Cols} {X F C : MixedDag.Lines}
  {den g : Wire} {D G : Sharing.Bus}

/-- The old value supplies the last summand and all out-of-range entries. -/
def inputs (m L b w : E) (x f : Cols) (lo j : E) : Cols := fun t =>
  selectBus t L (signPad (widthE (L*m) b) lo (x (t*m+j))) (signPad w lo (f j))

theorem inputs_ok (m L b w lo j : E) (hx : ColsOK z i x X) (hf : ColsOK z i f F) :
    ColsOK z i (inputs m L b w x f lo j)
      (MixedTail.inputs (val z i m) (val z i L) (val z i b) (val z i w) X F
        (val z i lo) (val z i j)) := by
  intro t
  have h := selectBus_ok t L (signPad_ok (widthE (L*m) b) lo (hx (t*m+j)))
    (signPad_ok w lo (hf j))
  rw [val_widthE] at h
  exact h

def dotB (U : StageCursor.Alu) (m L b p w : E) (x f : Cols) (lo j : E) (c : Cols) : Plan Wire :=
  U.zdot (tempE m L b p w) (L+1) (inputs m L b w x f lo j) c

theorem dotB_models (U : StageCursor.Alu) (m L b p w lo j : E)
    (hx : ColsOK z i x X) (hf : ColsOK z i f F) (hc : ColsOK z i c C) :
    Models z i (BusOK z i) (dotB U m L b p w x f lo j c)
      (MixedTail.dotB (val z i m) (val z i L) (val z i b) (val z i p) (val z i w)
        X F (val z i lo) (val z i j) C) := by
  unfold dotB MixedTail.dotB
  rw [← val_tempE z i m L b p w]
  exact U.zdot_models (tempE m L b p w) (L+1) (inputs_ok m L b w lo j hx hf) hc

def finish (U : StageCursor.Alu) (R : MixedCursor.Arithmetic) (m L b p w : E)
    (x f : Cols) (den g : Wire) (j : E) (c : Cols) : Plan Wire :=
  chain (dotB U m L b p w x f (read g (p+1)) j c) fun num =>
  R.grid (tempE m L b p w) num den g

theorem finish_models (U : StageCursor.Alu) (R : MixedCursor.Arithmetic) (m L b p w j : E)
    (hx : ColsOK z i x X) (hf : ColsOK z i f F) (hd : BusOK z i den D)
    (hg : BusOK z i g G) (hc : ColsOK z i c C) :
    Models z i (BusOK z i) (finish U R m L b p w x f den g j c)
      (Sharing.seqB (MixedTail.dotB (val z i m) (val z i L) (val z i b) (val z i p)
        (val z i w) X F (G (val z i p + 1)) (val z i j) C) fun num =>
        Sharing.gridTwosB (MixedTail.temp (val z i m) (val z i L) (val z i b) (val z i p)
          (val z i w)) num D G) := by
  unfold finish
  have h := dotB_models U m L b p w (read g (p+1)) j hx hf hc
  rw [hg.read] at h
  refine h.chain fun _ _ hn => ?_
  rw [← val_tempE z i m L b p w]
  exact R.grid_models (tempE m L b p w) hn hd hg

#print axioms inputs_ok
#print axioms dotB_models
#print axioms finish_models

end CCV.ScaleCursor
