import CCV.NamedCursor.FrontCoverage

namespace CCV.NamedCursor.Front
open Registers Replay Sharing IndexExpr NamedGraph
open CCV.IndexExpr.Shape (dim)

/-- The left child of the counter comparison under the accept gate. -/
def counterPin (m w n : Nat) :=
  let k := slots (height m w n) / 2
  base m w n (dataLen m w n) + (k + (k/2-1))

/-- The complement is nonempty even at zero dimensions. This is an actual
    predecessor two steps below the flag, not merely unused padding. -/
theorem counter_open (m w n s : Expr 0) (z : Nat) :
    let M := dim m z
    let W := dim w z
    let N := dim n z
    let C := front M W N (dim s z)
    let q := counterPin M W N
    q < C.size ∧ ¬ Known m w n s z q ∧
      ∃ a b d, C.gate (ok M W N) = .bin .and a b ∧ C.gate b = .bin .or q d := by
  intro M W N C q
  let p := dataLen M W N
  let h := 17 * Encoding.Extra.Named.size M W N + 16
  let t := slots h
  let k := slots (h+1)
  let c := slots (h+2)
  let b := base M W N p
  have pt : 0 < t := slots_pos _
  have sk : k = t + t + 1 := slots_step h
  have sc : c = k + k + 1 := slots_step (h+1)
  have he : q = b + (k + (t-1)) := by
    change b + (c/2 + (c/2/2-1)) = _
    omega
  have hp : p < lanes M W N := by unfold lanes p; omega
  have hj : k + (t-1) < c := by omega
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · rw [show C = front M W N (dim s z) from rfl, size]
    unfold b base
    rw [Nat.add_assoc]
    exact Nat.add_lt_add_left (lane_bound hp hj) _
  · change ¬ band M W N (base M W N p + (k+(t-1)))
    rw [band_at (m := M) (w := W) (n := N) hj]
    have hl : ¬p < length M W N := by unfold p dataLen; omega
    rw [Region.lane, ite_eq_right hl, ite_eq_right (Nat.lt_irrefl p),
      ite_eq_left (Nat.lt_succ_self p), Region.flag, Region.Contains]
    change ¬ (_ ∧ if k+(t-1) < c/2 then _ else if k+(t-1) < c/2+c/2 then
      Region.cmp.Contains (c/2) (k+(t-1)-c/2) else True)
    rw [show c/2 = k by omega, ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left, Region.cmp, Region.Contains, ite_eq_left (by omega)]
    exact fun h => h.2
  · have f : signal M W N (dim s z) p = Encoding.Extra.Named.accept M W N (dim s z) := by
      simp [signal, p, dataLen, Nat.not_lt.mpr (Nat.le_add_right _ _)]
    have first := slot_gate (dim s z) hp (j := c-1) (by change c-1 < c; omega)
    have second := slot_gate (dim s z) hp (j := k+(k-1)) (by change k+(k-1) < c; omega)
    let e := Encoding.Extra.Named.accept M W N (dim s z)
    rw [f] at first second
    change C.gate (b+(c-1)) = slot id (h+2) (Encoding.Circuit.clip (tape M W N) e) b (c-1) at first
    change C.gate (b+(k+(k-1))) = slot id (h+2) (Encoding.Circuit.clip (tape M W N) e) b (k+(k-1)) at second
    refine ⟨root b (h+1), root (b+k) (h+1), root (b+k+t) h, ?_, ?_⟩
    · change C.gate (b+(c-1)) = _
      rw [first, show c-1 = k+k by omega]
      unfold e Encoding.Extra.Named.accept
      rw [Encoding.Circuit.clip, slot, nodeGate, ite_eq_right (show ¬ k+k < k by omega),
        ite_eq_right (Nat.lt_irrefl _)]
    · change C.gate (b+k+(k-1)) = _
      rw [Nat.add_assoc, second]
      unfold e Encoding.Extra.Named.accept
      rw [Encoding.Circuit.clip, slot, nodeGate, ite_eq_right (show ¬ k+(k-1) < k by omega),
        ite_eq_left (show k+(k-1) < k+k by omega), Nat.add_sub_cancel_left]
      unfold Encoding.Counter.fits Words.ule Words.carry Words.CarryMap.feed
      rw [Encoding.Circuit.clip, slot, nodeGate, ite_eq_right (show ¬ k-1 < t by omega),
        ite_eq_right (show ¬ k-1 < t+t by omega), ← Nat.add_assoc]
      rfl

#print axioms spec
#print axioms one_hop
#print axioms counter_open

end CCV.NamedCursor.Front
