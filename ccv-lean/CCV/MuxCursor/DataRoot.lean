import CCV.SeriesDag.Graph

namespace CCV.MuxCursor.Data
open Sharing Mantissa Words.Bits SeriesDag SeriesDag.Dynamic RowLayout

theorem ultB_root (H w b : Nat) (x y : Bus) :
    (ultB H w x y b).out = root b (2*H+5) := rfl

def testRoot (b m B j t : Nat) : Nat :=
  let a := alignWidth B j
  let H := rounds a
  root (b + m*alignN B j + unitN a + t*ultN H a) (2*H+5)

theorem testB_root (b m B j t : Nat) (s : Bank) :
    (testB m B j s b).out t = testRoot b m B j t := rfl

theorem testRoot_bounds (b B j : Nat) {m t : Nat} (ht : t < m) :
    b ≤ testRoot b m B j t ∧ testRoot b m B j t < b + testN m B j := by
  let a := alignWidth B j
  let H := rounds a
  let base := b + m*alignN B j + unitN a
  constructor
  · simp only [testRoot, root, Nat.add_assoc]
    exact Nat.le_add_right ..
  · change _ < b + (m*alignN B j + (unitN a + m*ultN H a))
    rw [← Nat.add_assoc b, ← Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (root_lt (base + t*ultN H a) (2*H+5)) (end_lane ht base (ultN H a))

def runRoot (b m h t : Nat) : Nat :=
  let B := Defect.bits m h
  testRoot (b + iterateN m B h) m B h t

theorem runB_root {b m h : Nat} {p : Pins} (hs : (runB m h p b).size = runN m h) (t : Nat) :
    (runB m h p b).out t = runRoot b m h t := by
  let B := Defect.bits m h
  let r := iterateB m B p h b
  have hr : r.size = iterateN m B h := Nat.add_right_cancel
    (show r.size + testN m B h = iterateN m B h + testN m B h from hs)
  change (testB m B h r.out (b+r.size)).out t = _
  rw [testB_root, hr]
  rfl

private theorem before_mux {D : Replay.Dag} {a : Build Bus} {k N M : Nat} {src : Nat → Bus}
    (hb : Built D (seqB a (fun r => parB k (Encoded.muxN M) (fun i => Encoded.muxB M (src i) r)))
      (N + k * Encoded.muxN M)) :
    (a D.size).size = N :=
  Nat.add_right_cancel (Nat.add_left_cancel
    (show D.size + ((a D.size).size + k * Encoded.muxN M) = D.size + (N + k * Encoded.muxN M)
      from hb.size))

/-- Cancel the output mux allocation in the actual graph, without a supplied bank. -/
theorem run_size (w n m cap : Nat) :
    (runB (11*n) (BooleanValue.rounds (min n cap)) (pins n (terminal w n m))
      (inputs w n m + cost w n m)).size = runN (11*n) (BooleanValue.rounds (min n cap)) := by
  let h := BooleanValue.rounds (min n cap)
  have he := before_mux (D := circuit w n m cap) (M := 11*n) (k := 2*n)
    (a := runB (11*n) h (pins n (terminal w n m))) (N := runN (11*n) h)
    (src := portBus n (terminal w n m)) (Encoded.graph_built w n m cap).1
  rw [(size_exact w n m cap).2] at he
  exact he

theorem data_bounds (w n m cap : Nat) {t : Nat} (ht : t < 11*n) :
    let b := inputs w n m + cost w n m
    let h := BooleanValue.rounds (min n cap)
    let r := runB (11*n) h (pins n (terminal w n m)) b
    b ≤ r.out t ∧ r.out t < b + runN (11*n) h := by
  intro b h r
  let B := Defect.bits (11*n) h
  have he : r.out t = runRoot b (11*n) h t := runB_root (run_size w n m cap) t
  rw [he, runN, ← Nat.add_assoc b]
  obtain ⟨lo, hi⟩ := testRoot_bounds (b + iterateN (11*n) B h) B h ht
  exact ⟨Nat.le_trans (Nat.le_add_right ..) lo, hi⟩

#print axioms ultB_root
#print axioms testB_root
#print axioms testRoot_bounds
#print axioms runB_root
#print axioms run_size
#print axioms data_bounds

end CCV.MuxCursor.Data
