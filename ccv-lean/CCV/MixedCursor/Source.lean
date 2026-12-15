import CCV.MixedCursor.Scan
import CCV.PanelCursor.Input
import CCV.SeedCursor.Main
import CCV.OutCursor.Main
import CCV.BuildCursor.Uniform

namespace CCV.MixedCursor
open BuildCursor IndexExpr

def panel (m P k : E) : Panel := fun t j =>
  (FullGraph.Shape.panel (.ofExpr m) (.ofExpr P) (.ofExpr (k+1)) (.ofExpr t) (.ofExpr j)).term

theorem panel_ok (z i : Nat) (m P k : E) :
    PanelOK z i (panel m P k) (MixedInput.pin (val z i m) (val z i P) (val z i k+1)) :=
  fun t j => (FullGraph.Shape.panel (.ofExpr m) (.ofExpr P) (.ofExpr (k+1))
    (.ofExpr t) (.ofExpr j)).spec z (arg i)

variable (L : Lookup) (e : Nat) {z i r c : Nat}

def body (m P k : E) : Plan Unit :=
  let p := panel m P k
  chain ((SeedCursor.boot GridCursor.arithmetic).bank m P k) fun f =>
  chain (iterate L e m P k p f) ((OutCursor.output AluCursor.alu).out P k p)

theorem body_models (m P k : E) (hn : 3 ≤ val z i k+1) :
    Models z i (fun _ _ => True) (body L e m P k)
      (FullGraph.body hn e (val z i m) (val z i P)) := by
  have hp := panel_ok z i m P k
  unfold body FullGraph.body
  refine ((SeedCursor.boot GridCursor.arithmetic).models m P k hn).chain fun _ _ hx => ?_
  exact (iterate_models L e m P k hn hp hx).chain fun _ _ ht =>
    (OutCursor.output AluCursor.alu).models P k hp ht

private theorem extend_spec {α β : Type} {a : Plan α} {d : Sharing.Build β}
    {R : α → β → Prop} {b : E} {g : MuxCursor.Code} {C : Replay.Dag}
    (ha : Models z i R a d) (hb : val z i b = C.size)
    (hg : i < C.size → g.Spec z i (C.gate i)) (hi : i < (z+2)^r)
    (hw : Sharing.Safe C.size (d C.size)) (hc : i < (Sharing.compile C d).size) :
    (attach b a r g).Spec z i ((Sharing.compile C d).gate i) := by
  rw [Sharing.compile,Sharing.extend_decode hw hc]
  apply attach_spec ha hi
  · rw [hb]
    intro hl _
    rw [ite_eq_right (Nat.not_lt.mpr hl)]
  · rw [hb]
    intro ht
    have hl := ht.resolve_right (Nat.not_le.mpr hc)
    rw [ite_eq_left hl]
    exact hg hl

def frontSize (m P k : E) := (MixedRoots.Layout.front (.ofExpr m) (.ofExpr P) (.ofExpr (k+1))).term

def source (m P k : E) (r : Nat) : MuxCursor.Code :=
  attach (frontSize m P k) (body L e m P k) r (PanelCursor.input.code m P (k+1) r)

theorem source_spec (m P k : E) (hb : FullGraph.Budget e c) (hn : 3 ≤ val z i k+1)
    (hi : i < (z+2)^r) (hc : i < (FullGraph.graph hn e (val z i m) (val z i P)).size) :
    (source L e m P k r).Spec z i ((FullGraph.graph hn e (val z i m) (val z i P)).gate i) := by
  let C := MixedInput.circuit (val z i m) (val z i P) (val z i k+1)
  have he : val z i (frontSize m P k) = C.size :=
    (MixedRoots.Layout.front (.ofExpr m) (.ofExpr P) (.ofExpr (k+1))).spec z (arg i)
  have hs := PanelCursor.input.spec (z := z) (r := r) (i := i) m P (k+1) hi
  dsimp only at hs
  rw [show val z i (k+1) = val z i k+1 from rfl] at hs
  have hw := (FullGraph.physical hn hb (val z i m) (val z i P)).1
  unfold source FullGraph.graph
  exact extend_spec (C := C) (g := PanelCursor.input.code m P (k+1) r) (b := frontSize m P k)
    (d := FullGraph.body hn e (val z i m) (val z i P)) (a := body L e m P k)
    (body_models L e m P k hn) he hs hi hw hc

#print axioms panel_ok
#print axioms body_models
#print axioms source_spec

end CCV.MixedCursor
