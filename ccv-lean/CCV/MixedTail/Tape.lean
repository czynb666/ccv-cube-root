import CCV.MixedTail.Compile
import CCV.Encoding.ExtraBits

namespace CCV.MixedTail
open Sharing MixedSeries
open MixedDag (Lines ZVec VecAt compile_lines)
open MixedClear (U width)
open Series (IVec radix)

def inputN (m L b w : Nat) := width (L*m) b + L*m*width (L*m) b + m*w
def block (s w : Nat) : Lines := fun i j => s + (i*w+j)

def program (m L b p w : Nat) : Build Lines :=
  let B := width (L*m) b
  advanceB m L b p w id (block B B) (block (B+L*m*B) w)

def graph (m L b p w : Nat) := fromInputs (inputN m L b w) (program m L b p w)
def outputs (m L b p w : Nat) := ports m L b p w (inputN m L b w)

private def digit (w : Nat) (x : IVec) (i : Nat) :=
  (x (i/w) % radix w).toNat.testBit (i%w)

/-- One unsigned word, then the signed series and old words, low bit first. -/
def tape (m L b w d : Nat) (z old : IVec) : List Bool :=
  let B := width (L*m) b
  List.ofFn fun i : Fin (inputN m L b w) =>
    if i.val < B then Encoding.Extra.digit d i.val
    else if i.val < B+L*m*B then digit B z (i.val-B)
    else digit w old (i.val-(B+L*m*B))

theorem tape_length (m L b w d : Nat) (z old : IVec) :
    (tape m L b w d z old).length = inputN m L b w := List.length_ofFn

variable {m L b p w d : Nat} {z old : IVec} {v : Trace}

private theorem word_block {u n s N : Nat} {xs : List Bool} {x : IVec}
    (hr : Rep v (inputEnv xs) N 0 N id Words.Expr.var) (hs : s+n*u ≤ N)
    (he : ∀ j, j < n*u → inputEnv xs (s+j) = digit u x j)
    (hf : ∀ i, i < n → Words.FitsSigned u (x i)) :
    ZVec v (inputEnv xs) N 0 u n (block s u) x := by
  intro i hi
  refine ⟨_,?_,SeriesDag.sval_literal _ (hf i hi)⟩
  intro j hj
  have hp := lane_bound hi hj
  have h := hr (s+(i*u+j)) (by omega)
  refine ⟨h.lt, h.eval.trans ?_, h.depth⟩
  change inputEnv xs (s+(i*u+j)) = (x i % radix u).toNat.testBit j
  rw [he _ hp, digit, (lane_unpack i hj).1, (lane_unpack i hj).2]

theorem tape_rep (hd : d < 2^width (L*m) b)
    (hz : ∀ i, i < L*m → Words.FitsSigned (width (L*m) b) (z i))
    (ho : ∀ i, i < m → Words.FitsSigned w (old i))
    (hr : Rep v (inputEnv (tape m L b w d z old)) (inputN m L b w) 0 (inputN m L b w) id Words.Expr.var) :
    let B := width (L*m) b
    let ρ := inputEnv (tape m L b w d z old)
    let s := inputN m L b w
    U v ρ s 0 B id d ∧ ZVec v ρ s 0 B (L*m) (block B B) z ∧
      ZVec v ρ s 0 w m (block (B+L*m*B) w) old := by
  intro B ρ s
  have he (i : Nat) (hi : i < s) : ρ i = if i < B then Encoding.Extra.digit d i
      else if i < B+L*m*B then digit B z (i-B) else digit w old (i-(B+L*m*B)) := by
    unfold ρ inputEnv tape
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn]
    rfl
  have se : s = B+L*m*B+m*w := rfl
  refine ⟨⟨_,?_,Encoding.Extra.val_binary ρ hd⟩,word_block hr (by omega) ?_ hz,
    word_block hr (Nat.le_refl _) ?_ ho⟩
  · intro i hi
    have h := hr i (show i < s by omega)
    exact ⟨h.lt, h.eval.trans ((he i (by omega)).trans (ite_eq_left hi)), h.depth⟩
  · intro j hj
    change ρ (B+j) = _
    rw [he _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · intro j hj
    change ρ (B+L*m*B+j) = _
    rw [he _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem tape_correct (hd : 0 < d) (hu : d < 2^width (L*m) b)
    (hz : ∀ i, i < L*m → Words.FitsSigned (width (L*m) b) (z i))
    (ho : ∀ i, i < m → Words.FitsSigned w (old i)) :
    Mantissa.Built (inputsDag (inputN m L b w)) (program m L b p w) (advanceN m L b p w) ∧
    VecAt (graph m L b p w) (tape m L b w d z old) (advanceD m L b p w) (outWidth m L b p w) m
      (outputs m L b p w) (advance m L d (2^p) z old) := by
  let f := program m L b p w
  let N := inputN m L b w
  let xs := tape m L b w d z old
  obtain ⟨ha,hs,hx⟩ := tape_rep hu hz ho (inputs_rep N f xs)
  have h := advance_spec (p := p) hd ha hs hx
  rw [Nat.zero_add] at h
  have he : outputs m L b p w = (f N).out := (advanceB_out ..).symm
  rw [he]
  exact compile_lines (D := inputsDag N) (f := f) (xs := xs) h

#print axioms tape_length
#print axioms tape_rep
#print axioms tape_correct

end CCV.MixedTail
