import CCV.MixedBridge.IntegerTick
import CCV.MixedSchedule.Route
import CCV.MixedSchedule.BootBits

namespace CCV.MixedBridge
open MixedSchedule Spin Slots Sharing

variable {P k i j : Nat} {hn : 3 ≤ k+1} {rs : List (Mix.Node (k+1))}
  {f : Tape P (k+1)} {u : Trace} {ρ : Env} {a d W : Nat} {src : Bus} {ys : MixedDag.Lines}

def unmasked (P k : Nat) (z : Series.IVec) : Bank P (k+1) := fun i c =>
  BitVec.ofInt (width P (k+1)) (z (lane k i.val c.val))

def digits (P k j : Nat) (rs : List (Mix.Node (k+1))) (f : Tape P (k+1)) :=
  codes (coords P (k+1)) (degree P (k+1)) (grid P (k+1)) (entries P k j rs f) (words f)

theorem empty_digits (hj : j ≤ stages P) (hp : rs.length ≤ pad P)
    (hs : AtStage hn P j rs (load f)) {i : Fin (pad P)} (hi : rs.length ≤ i.val)
    (h0 : load f i = Coordinates.encode (scalar 0)) (c : Fin (k+1)) :
    digits P k j rs f (lane k i c) = 0 := by
  have hr := (coefficients hj hp hs).1
  obtain ⟨ho,hx⟩ := MixedTensor.stage hs (P := pad P) (Nat.le_max_left ..) hp
  have he := MixedSeries.advance_eq hr ho hx (lane_lt i.isLt c.isLt) (words_exact f i c)
  have hz (t : Nat) : MixedTensor.flat (pad P) rs.length
      (Mix.tables hn (Mix.scale j) rs (load f) (degree P (k+1)))
      (t * (pad P * (k+1)) + lane k i c) = 0 := by
    rw [lane, ← Nat.add_assoc, ← MixedTensor.start, MixedTensor.flat_pad _ hi i.isLt c.isLt]
  have hempty : Series.rs (degree P (k+1)) (fun t => (1/8 : Rat)^(t+1) *
      MixedTensor.flat (pad P) rs.length (Mix.tables hn (Mix.scale j) rs (load f) (degree P (k+1)))
        (t * (pad P * (k+1)) + lane k i c)) = 0 :=
    MixedSeries.rs_zero_of fun t _ => by rw [hz t, Rat.mul_zero]
  rw [MixedSeries.atEighth,coords,constant_at _ _ c.isLt,component_at,h0,component_zero,hempty,Rat.zero_add] at he
  exact he.trans (by simp [Grid.code,Words.roundGrid,Words.roundNat])

theorem unmasked_tick (hj : j < stages P) (hp : rs.length ≤ pad P)
    (hs : AtStage hn P j rs (load f))
    (hz : ∀ i, rs.length ≤ i → load f i = Coordinates.encode (scalar 0)) :
    send (unmasked P k (digits P k j rs f)) = integerTick P k j rs f := by
  apply congrArg send
  funext i c
  change BitVec.ofInt _ (digits P k j rs f (lane k i c)) =
      write P k rs.length (digits P k j rs f) i c
  rw [write]
  split
  · rfl
  next h =>
    have hi := Nat.le_of_not_lt h
    rw [empty_digits (Nat.le_of_lt hj) hp hs hi (hz _ hi)]
    simp

def wordsIn (w : Nat) (src : Bus) : MixedDag.Lines := fun i j => src (i*w+j)
def flatten (w : Nat) (ys : MixedDag.Lines) : Bus := fun i => ys (i/w) (i%w)

theorem rep_words (h : Route.TapeWires u ρ a d f src) :
    MixedDag.ZVec u ρ a d (width P (k+1)) (coords P (k+1)) (wordsIn (width P (k+1)) src) (words f) := by
  intro t ht
  let i : Fin (pad P) := ⟨t/(k+1),(Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr ht⟩
  let c : Fin (k+1) := ⟨t%(k+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have he : lane k i c = t := by
    unfold lane i c; simp only [Nat.mul_comm (t/(k+1)),Nat.div_add_mod]
  rw [← he, words_at]
  let cell := takeBank f i c
  refine ⟨fun j => .lit (cell.getLsbD j),?_,word_sval (fun _ _ => rfl)⟩
  intro j hj
  have hv := h (pin i c ⟨j,hj⟩)
  have hz : f (pin i c ⟨j,hj⟩) = cell.getLsbD j := by
    simpa only [send_take] using send_pin (takeBank f) i c ⟨j,hj⟩
  rw [hz] at hv
  exact hv

theorem rep_flatten {z : Series.IVec} (hw : width P (k+1) ≤ W)
    (h : MixedDag.ZVec u ρ a d W (coords P (k+1)) ys z) :
    Route.TapeWires u ρ a d (send (unmasked P k z)) (flatten (width P (k+1)) ys) := by
  intro x
  let r := splitAt (u := coords P (k+1)) (v := width P (k+1)) x
  let q := splitAt (u := pad P) (v := k+1) r.1
  have he : pin q.1 q.2 r.2 = x := by
    exact (congrArg (fun z => pair z r.2) (pair_split (u := pad P) (v := k+1) r.1)).trans
      (pair_split (u := coords P (k+1)) (v := width P (k+1)) x)
  rw [← he,send_pin]
  let j := lane k q.1 q.2
  have hj : j < coords P (k+1) := lane_lt q.1.isLt q.2.isLt
  obtain ⟨y,hy,ey⟩ := h j hj
  have hb := hy r.2 (Nat.lt_of_lt_of_le r.2.isLt hw)
  have hv := Boot.low_bit ρ y r.2.isLt hw
  rw [ey] at hv
  have ha : flatten (width P (k+1)) ys (pin q.1 q.2 r.2) = ys j r.2 := by
    change ys ((j*width P (k+1)+r.2.val)/width P (k+1))
      ((j*width P (k+1)+r.2.val)%width P (k+1)) = _
    rw [(lane_unpack j r.2.isLt).1,(lane_unpack j r.2.isLt).2]
  rw [ha]
  exact ⟨hb.lt,hb.eval.trans hv,hb.depth⟩

#print axioms empty_digits
#print axioms unmasked_tick
#print axioms rep_words
#print axioms rep_flatten

end CCV.MixedBridge
