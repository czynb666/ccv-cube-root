import CCV.NamedCursor.FrontCode

namespace CCV.NamedCursor.Front.Piece
open Registers Replay Sharing IndexExpr TreeCursor

variable {v z cut : Nat} {x : Bank v} {a : Region}
  {leaf : Expr v → Piece v} {f : Nat → Words.Expr}

theorem tracks_fold_at (conj : Bool) (t : Nat) (n off : Expr v)
    (hf : ∀ i : Expr v, Tracks z x cut (f (i.eval z x)) a (leaf i)) :
    Tracks z x cut (Fold.tree conj (n.eval z x) (fun i => f (off.eval z x + i)))
      (a.fold t (n.eval z x)) (fold conj leaf t n off) := by
  induction t generalizing n off with
  | zero | succ t ih =>
    rw [Region.fold, fold]
    by_cases h : n.eval z x < 1
    · rw [ite_eq_left h, show n.eval z x = 0 by omega, Fold.tree_zero]
      exact Tracks.left h (Tracks.lit _)
    apply Tracks.right h
    rw [ite_eq_right h]
    by_cases h' : n.eval z x < 2
    · rw [ite_eq_left h', show n.eval z x = 1 by omega, Fold.tree_one, Nat.add_zero]
      exact Tracks.left h' (hf off)
    apply Tracks.right h'
    rw [ite_eq_right h', Fold.tree_split conj _ (by omega)]
    simp only [← Nat.add_assoc]
    first
    | exact Tracks.fork (by cases conj <;> rfl) (ih (n/2) off) (ih (n-n/2) (off+n/2))
    | cases conj <;> first
      | exact Tracks.or Tracks.hole Tracks.hole
      | exact Tracks.and Tracks.hole Tracks.hole

theorem tracks_fold (conj : Bool) (t : Nat) (n : Expr v)
    (hf : ∀ i : Expr v, Tracks z x cut (f (i.eval z x)) a (leaf i)) :
    Tracks z x cut (Fold.tree conj (n.eval z x) f)
      (a.fold t (n.eval z x)) (fold conj leaf t n 0) := by
  have e := tracks_fold_at conj t n 0 hf
  rwa [show (0 : Expr v).eval z x = 0 from rfl, show (fun i => f (0+i)) = f by simp] at e

theorem tracks_cmp (h n : Nat) (l r : Words.Word) :
    Tracks z x cut (Words.ule h n l r) .cmp cmp := by
  unfold Words.ule Words.carry Words.CarryMap.feed
  exact Tracks.or Tracks.hole (Tracks.and Tracks.hole (Tracks.lit true))

theorem tracks_below (m w n i j : Nat) :
    Tracks z x cut (Encoding.Extra.Named.below m w n i j) .ltTest below :=
  Tracks.neg (tracks_cmp ..)

theorem tracks_active (m w n j : Nat) :
    Tracks z x cut (Encoding.Extra.Named.active m w n j) .active active :=
  Tracks.neg (Tracks.and (tracks_cmp ..) (tracks_cmp ..))

theorem tracks_emit (m w n i k j : Nat) :
    Tracks z x cut (NamedGraph.emitBit m w n i k j) .emit emit :=
  Tracks.and (tracks_active ..) (Tracks.and Tracks.hole Tracks.hole)

theorem tracks_flag (m : Nat) (w n : Expr v) (s : Nat) :
    Tracks z x cut (Encoding.Extra.Named.accept m (w.eval z x) (n.eval z x) s)
      (.flag (w.eval z x) (n.eval z x)) (flag w n) := by
  let W := w.eval z x
  let N := n.eval z x
  have hw := tracks_fold (z := z) (x := x) (cut := cut) (a := .ltTest)
    (leaf := fun _ => below) (f := fun i => Encoding.Extra.Named.below m W N (2+i) m)
    true 1 w (fun _ => tracks_below ..)
  have hn := tracks_fold (z := z) (x := x) (cut := cut) (a := .fork .ltTest .ltTest)
    (leaf := fun _ => fork .and below below) (f := fun j => Words.Expr.and
      (Encoding.Extra.Named.below m W N (Encoding.Extra.Named.left W j) W)
      (Encoding.Extra.Named.below m W N (Encoding.Extra.Named.right W N j) W))
    true 1 n (fun _ => Tracks.and (tracks_below ..) (tracks_below ..))
  unfold Encoding.Extra.Named.accept Encoding.Extra.Named.rangeExpr Encoding.Counter.fits
  exact Tracks.and (Tracks.and (Tracks.and (tracks_cmp ..) (tracks_below ..)) (Tracks.and hw hn))
    (tracks_cmp ..)

#print axioms tracks_fold
#print axioms tracks_flag

end CCV.NamedCursor.Front.Piece
