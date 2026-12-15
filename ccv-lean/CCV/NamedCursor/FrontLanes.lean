import CCV.NamedCursor.FrontFold

namespace CCV.NamedCursor.Front.Piece
open Registers Replay Sharing IndexExpr TreeCursor NamedGraph
open CCV.Encoding.Extra.Named (size query)

variable {v z cut : Nat} {x : Bank v}

theorem tracks_source (m w n i k : Expr v) :
    let M := m.eval z x
    let W := w.eval z x
    let N := n.eval z x
    let I := i.eval z x
    let K := k.eval z x
    Tracks z x (tape M W N) (if I < W then sourceBit M W N I K else .lit false) .all
      (source m w n i k) := by
  intro M W N I K
  unfold source
  by_cases hi : I < W
  · rw [ite_eq_left hi, sourceBit]
    apply Tracks.left hi
    by_cases hk : K < 3
    · rw [ite_eq_left hk]
      apply Tracks.left hk
      apply Tracks.full
      apply Twig.tracks_bit
      rw [Twig.eval_digit, MuxCursor.Bit.digit_testBit]
      rfl
    rw [ite_eq_right hk]
    apply Tracks.right hk
    by_cases ha : K-3 < size M W N
    · rw [ite_eq_left (by unfold bits; omega), Words.Wire.low, ite_eq_left ha]
      refine Tracks.left ?_ ?_
      · exact ha
      exact Tracks.copy (a := Roots.lengthCode m w n) (m + Roots.field m w n * (2+i) + (k-3))
    refine Tracks.right ?_ ?_
    · exact ha
    split
    · rw [Words.Wire.low, ite_eq_right ha]
      exact Tracks.lit false
    · exact Tracks.lit false
  rw [ite_eq_right hi]
  exact Tracks.right hi (Tracks.lit false)

theorem tracks_description (m w n p : Expr v) :
    let M := m.eval z x
    let W := w.eval z x
    let N := n.eval z x
    Tracks z x (tape M W N) (NamedGraph.description M W N (p.eval z x))
      (.fork .all (.fold .emit 1 N)) (description m w n p) := by
  intro M W N
  let d := stride m w n
  let i := p/d
  let k := p%d
  exact Tracks.or (tracks_source m w n i k) (tracks_fold
    (f := emitBit M W N (i.eval z x) (k.eval z x)) (leaf := fun _ => emit)
    false 1 n (fun _ => tracks_emit ..))

def test (m w n p j : Nat) : Words.Expr :=
  if p.testBit j then query m w n j else .not (query m w n j)

theorem mask_tree {m w n p : Nat} (hp : p < channels w n) :
    Encoding.eqWordConst (bits m w n) p (query m w n) =
      Fold.tree true (bits m w n) (test m w n p) := by
  have h : w+n < 2 ^ size m w n := Encoding.Extra.fits (by omega)
  have h' : p < 2 ^ bits m w n := by
    rw [bits, Nat.pow_succ]
    unfold channels rows at hp
    omega
  rw [Encoding.eqWordConst, ite_eq_left h']
  with_unfolding_all rfl

theorem tracks_check (m w n : Nat) (p off : Expr v) :
    Tracks z x cut (test m w n (p.eval z x) (off.eval z x)) .check (check p off) := by
  unfold check test Encoding.Extra.Named.query Encoding.Extra.Named.address
  rw [Encoding.Extra.Named.size, Encoding.Extra.width, Words.Wire.pick]
  unfold Words.Wire.choose
  have hd : (Twig.digit p off).eval z x = ((p.eval z x).testBit (off.eval z x)).toNat := by
    rw [Twig.eval_digit, MuxCursor.Bit.digit_testBit]
  cases hb : (p.eval z x).testBit (off.eval z x) with
  | false =>
    rw [hb] at hd
    apply Tracks.left (by rw [hd]; exact Nat.zero_lt_one)
    exact Tracks.neg (Tracks.or Tracks.hole Tracks.hole)
  | true =>
    rw [hb] at hd
    apply Tracks.right (by rw [hd]; exact Nat.lt_irrefl 1)
    exact Tracks.or (Tracks.and Tracks.hole Tracks.hole) (Tracks.and Tracks.hole Tracks.hole)

theorem tracks_mask (m w n p : Expr v)
    (hp : p.eval z x < channels (w.eval z x) (n.eval z x)) :
    let M := m.eval z x
    let W := w.eval z x
    let N := n.eval z x
    Tracks z x cut (Encoding.eqWordConst (bits M W N) (p.eval z x) (query M W N))
      (.fold .check 1 (bits M W N)) (fold true (check p) 1 (Roots.field m w n + 1) 0) := by
  intro M W N
  rw [mask_tree hp]
  exact tracks_fold (f := test M W N (p.eval z x)) true 1 (Roots.field m w n+1)
    (tracks_check M W N p)

theorem tracks_lane (m w n p : Expr v) (s : Nat)
    (hp : p.eval z x < lanes (m.eval z x) (w.eval z x) (n.eval z x)) :
    let M := m.eval z x
    let W := w.eval z x
    let N := n.eval z x
    Tracks z x (tape M W N) (signal M W N s (p.eval z x)) (Region.lane M W N (p.eval z x))
      (lane m w n p) := by
  intro M W N
  let i := p.eval z x
  rw [lane, signal, Region.lane]
  by_cases hl : i < length M W N
  · rw [ite_eq_left hl, ite_eq_left hl]
    exact Tracks.left hl (tracks_description m w n p)
  rw [ite_eq_right hl, ite_eq_right hl]
  apply Tracks.right hl
  by_cases hd : i < dataLen M W N
  · rw [ite_eq_left hd, ite_eq_left hd]
    exact Tracks.left hd (Tracks.copy (a := Roots.lengthCode m w n) (p-(w+n)*stride m w n))
  rw [ite_eq_right hd, ite_eq_right hd]
  apply Tracks.right hd
  by_cases he : i = dataLen M W N
  · have h : i < dataLen M W N+1 := by omega
    rw [ite_eq_left he, ite_eq_left h]
    exact Tracks.left h (tracks_flag M w n s)
  have h : ¬ i < dataLen M W N+1 := by omega
  rw [ite_eq_right he, ite_eq_right h]
  apply Tracks.right h
  apply tracks_mask m w n (p-(Roots.inputCount m w n+1))
  change i - (dataLen M W N+1) < channels W N
  change i < dataLen M W N+1+channels W N at hp
  omega

#print axioms tracks_source
#print axioms tracks_description
#print axioms tracks_mask
#print axioms tracks_lane

end CCV.NamedCursor.Front.Piece
