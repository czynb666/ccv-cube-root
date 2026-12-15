import CCV.Mantissa.UpdateDefs

namespace CCV.Mantissa
open Words Words.Bits Sharing

variable {v : Trace} {ρ : Env} {s d z B W j : Nat}
  {an aa ab ak aq : Bus} {n a b k q : Word}

private theorem updatePad_rep {w : Nat} {ax : Bus} {x : Word} (t : Nat)
    (hz : Bit v ρ s d z (.lit false)) (hx : Sharing.Rep v ρ s d w ax x) :
    Sharing.Rep v ρ s d t (updatePad w z ax) (Wire.low w x) := by
  intro i _
  unfold updatePad Wire.low
  split
  · exact hx i ‹_›
  · exact hz

private theorem updatePush_rep {ap : Bus} {p : Word}
    (hz : Bit v ρ s d z (.lit false)) (hp : Sharing.Rep v ρ s d (2*max B W) ap p) :
    Sharing.Rep v ρ s d (updateWidth B W) (fun i => if 1 ≤ i then ap (i-1) else z)
      (Wire.push 1 p) := by
  intro i hi
  unfold updateWidth at hi
  dsimp only [Wire.push]
  split
  · exact hp (i-1) (by omega)
  · exact hz

/-- Even when `W = 0`, the divider's internal bus has `B+2` readable bits. -/
theorem updateQuotB_spec (hz : Bit v ρ s d z (.lit false)) (hn : Sharing.Rep v ρ s d B an n)
    (ha : Sharing.Rep v ρ s d W aa a) (hb : Sharing.Rep v ρ s d W ab b) :
    Spec v s (updateQuotB B W z an aa ab) (updateQuotN B W) (fun u =>
      Sharing.Rep v ρ (s+updateQuotN B W) (d+updateQuotD B W) (B+2) u (updateQuot B W n a b)) := by
  dsimp only [updateQuotB, updateQuotN, updateQuotD, updateQuot]
  rw [← Nat.add_assoc s, ← Nat.add_assoc d]
  let w := max B W
  refine Spec.seq (timesB_spec (rounds (2*w)) (updatePad_rep w hz hn) (updatePad_rep w hz ha)) ?_
  intro p hp
  have hz' := hz.mono (Nat.le_add_right s (timesN (rounds (2*w)) w))
    (Nat.le_add_right d (timesD (rounds (2*w))))
  apply (divideB_full_spec (updatePush_rep (B := B) (W := W) hz' hp)
    (updatePad_rep _ hz' (hb.mono (by omega) (by omega)))).map
  intro _ h
  apply h.take
  have := divBits_gt (updateWidth B W)
  unfold updateWidth at *
  omega

theorem updateMantB_spec (hq : Sharing.Rep v ρ s d (B+2) aq q) :
    Spec v s (updateMantB B aq) (updateMantN B) (fun u =>
      Sharing.Rep v ρ (s+updateMantN B) (d+updateMantD) B u (updateMant B q)) := by
  have slice (t : Nat) (ht : t ≤ 2) :
      Sharing.Rep v ρ s d B (fun i => aq (t+i)) (Wire.drop (B+2) t q) := by
    intro i hi
    rw [Wire.drop, Wire.low, ite_eq_left (by omega)]
    exact hq _ (by omega)
  rw [updateMantB, updateMantN, updateMantD, updateMant, ← Nat.add_assoc s, ← Nat.add_assoc d]
  refine Spec.seq (chooseB_spec (hq B (by omega)) (slice 1 (by decide)) (hq.take (by omega))) ?_
  intro lo hl
  exact chooseB_spec ((hq (B+1) (by omega)).mono (by omega) (by omega))
    ((slice 2 (by decide)).mono (by omega) (by omega)) hl

theorem updateExpB_spec (hz : Bit v ρ s d z (.lit false)) (hq : Sharing.Rep v ρ s d (B+2) aq q)
    (hk : Sharing.Rep v ρ s d (updateKBits j) ak k) :
    Spec v s (updateExpB B j z aq ak) (updateExpN j) (fun u =>
      Sharing.Rep v ρ (s+updateExpN j) (d+updateExpD j) (updateKBits (j+1)) u (updateExp B j q k)) := by
  dsimp only [updateExpB, updateExpN, updateExpD, updateExp, updateDelta]
  rw [← Nat.add_assoc s, ← Nat.add_assoc d]
  have hh := hq (B+1) (by omega)
  refine Spec.seq (activeB_spec (hq B (by omega)) hh) ?_
  intro low hl
  have hz' := hz.mono (Nat.le_add_right s (slots 2)) (Nat.le_add_right d 3)
  refine addB_spec _ (updatePad_rep _ hz' (hk.mono (by omega) (by omega)))
    (updatePad_rep _ hz' ?_)
  intro i _
  dsimp only
  split
  · exact hl
  · exact hh.mono (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem updateB_spec (hn : Sharing.Rep v ρ s d B an n) (ha : Sharing.Rep v ρ s d W aa a)
    (hb : Sharing.Rep v ρ s d W ab b) (hk : Sharing.Rep v ρ s d (updateKBits j) ak k) :
    Spec v s (updateB B W j an aa ab ak) (updateN B W j) (fun u =>
      Sharing.Rep v ρ (s+updateN B W j) (d+updateD B W j) B u.1 (updateWords B W j n a b k).1 ∧
      Sharing.Rep v ρ (s+updateN B W j) (d+updateD B W j) (updateKBits (j+1)) u.2
        (updateWords B W j n a b k).2) := by
  dsimp only [updateB, updateWords, updateN, updateD]
  rw [← Nat.add_assoc s, ← Nat.add_assoc (s+1), ← Nat.add_assoc (s+1+updateQuotN B W),
    ← Nat.add_assoc d]
  refine Spec.seq (treeLitB_spec (ρ := ρ) false) ?_
  intro az hz
  refine Spec.seq (updateQuotB_spec (hz.mono (Nat.le_refl _) (Nat.zero_le d))
    (hn.mono (Nat.le_succ s) (Nat.le_refl d)) (ha.mono (Nat.le_succ s) (Nat.le_refl d))
    (hb.mono (Nat.le_succ s) (Nat.le_refl d))) ?_
  intro u hq
  refine Spec.seq (updateMantB_spec hq) ?_
  intro m hm
  have hq' := hq.mono (Nat.le_add_right _ (updateMantN B)) (Nat.le_refl _)
  have hs := Nat.le_trans (Nat.le_add_right (s+1) (updateQuotN B W))
    (Nat.le_add_right _ (updateMantN B))
  refine Spec.seq (m := 0) (updateExpB_spec (hz.mono hs (Nat.zero_le _)) hq'
    (hk.mono (Nat.le_trans (Nat.le_succ _) hs) (Nat.le_add_right _ _))) ?_
  intro e he
  apply Spec.pure
  exact ⟨hm.mono (Nat.le_add_right _ _) (Nat.add_le_add_left (Nat.le_max_left _ _) _),
    he.mono (Nat.le_refl _) (Nat.add_le_add_left (Nat.le_max_right _ _) _)⟩

theorem updateQuotB_size (B W z : Nat) (n a b : Bus) (s : Nat) :
    (updateQuotB B W z n a b s).size = updateQuotN B W := by
  simp only [updateQuotB, updateQuotN, seqB, timesB_size, divideB_size]

theorem updateMantB_size (B : Nat) (q : Bus) (s : Nat) :
    (updateMantB B q s).size = updateMantN B := rfl

theorem updateExpB_size (B j z : Nat) (q k : Bus) (s : Nat) :
    (updateExpB B j z q k s).size = updateExpN j := rfl

theorem updateB_size (B W j : Nat) (n a b k : Bus) (s : Nat) :
    (updateB B W j n a b k s).size = updateN B W j := by
  simp only [updateB, seqB, updateQuotB_size, updateMantB_size, updateExpB_size, pureB,
    Nat.add_zero, updateN]
  rfl

#print axioms updateQuotB_spec
#print axioms updateMantB_spec
#print axioms updateExpB_spec
#print axioms updateB_spec
#print axioms updateB_size

end CCV.Mantissa
