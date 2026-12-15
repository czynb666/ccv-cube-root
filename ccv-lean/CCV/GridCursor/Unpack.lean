import CCV.GridCursor.Core

namespace CCV.GridCursor
open BuildCursor

/-- The width test selects a whole block, including both output addresses. -/
private def byWidth (w : E) (l r : Plan SignedWire) : Plan SignedWire := fun b =>
  let a := l b
  let d := r b
  ⟨.iteLt w 1 a.size d.size,
    (.iteLt w 1 a.out.1 d.out.1, .iteLt w.wk 1 a.out.2 d.out.2),
    fun j k => dispatch w 1 (a.emit j k) (d.emit j k)⟩

private theorem byWidth_models {z i : Nat} {w : E} {l r : Plan SignedWire}
    {p : Sharing.Build Sharing.SignedBus}
    (hl : val z i w < 1 → Models z i (SignedOK z i) l p)
    (hr : 1 ≤ val z i w → Models z i (SignedOK z i) r p) :
    Models z i (SignedOK z i) (byWidth w l r) p := by
  intro b
  have pick {a d n : Nat} (ha : val z i w < 1 → a = n) (hd : 1 ≤ val z i w → d = n) :
      (if val z i w < 1 then a else d) = n := by
    split
    · exact ha ‹_›
    · exact hd (Nat.le_of_not_lt ‹_›)
  refine ⟨pick (fun h => (hl h b).size) (fun h => (hr h b).size),
    ⟨pick (fun h => (hl h b).out.1) (fun h => (hr h b).out.1), ?_⟩,
    fun j k hi hj => dispatch_spec (fun h => (hl h b).gate j k hi hj)
      (fun h => (hr h b).gate j k hi hj)⟩
  intro t
  change (if wireVal z i w.wk t < 1 then wireVal z i (l b).out.2 t else
    wireVal z i (r b).out.2 t) = _
  rw [wk]
  exact pick (fun h => (hl h b).out.2 t) (fun h => (hr h b).out.2 t)

def unpack (neg : Neg) (w : E) (x : Wire) : Plan SignedWire :=
  let s := read x (w-1)
  byWidth w (chain (literal false) fun a => skip (a, x))
    (chain (neg w s x) fun y => skip (s, y))

theorem unpack_models {neg : Neg} (hn : NegSpec neg) {z i : Nat} (w : E) {x X}
    (hx : BusOK z i x X) :
    Models z i (SignedOK z i) (unpack neg w x) (Sharing.unpackB (val z i w) X) := by
  apply byWidth_models
  · intro h
    rw [Nat.lt_one_iff.mp h, Sharing.unpackB]
    exact (literal_models z i false).chain fun _ _ ha => skip_models ⟨ha, hx⟩
  · intro h
    cases hw : val z i w with
    | zero => omega
    | succ k =>
      have hs : val z i (read x (w-1)) = X k := by
        rw [hx.read]
        change X (val z i w - 1) = X k
        rw [hw]; rfl
      have hm := hn w (read x (w-1)) hx
      rw [hw, hs] at hm
      rw [Sharing.unpackB]
      exact hm.chain fun _ _ hy => skip_models ⟨hs, hy⟩

#print axioms unpack_models

end CCV.GridCursor
