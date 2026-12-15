import CCV.Sharing.DivDefs

namespace CCV.Sharing
open Words Words.Bits

theorem ladderStepB_size (H t j : Nat) (p g : Bus) (b : Nat) :
    (ladderStepB H t j p g b).size = ladderStepN H t := by
  simp only [ladderStepB, seqB, timesB_size, unitB_size, addB_size, pureB, Nat.add_zero,
    ladderStepN]

theorem ladderN_succ (H t k : Nat) :
    ladderN H t (k+1) = ladderN H t k + ladderStepN H t := by
  rw [ladderN, Nat.succ_mul, ← Nat.add_assoc, ladderN]

theorem ladderB_size (H t s : Nat) (z : Bus) (k b : Nat) :
    (ladderB H t s z k b).size = ladderN H t k := by
  induction k with
  | zero => simp [ladderB, ladderN, seqB, pureB]
  | succ k ih =>
    rw [ladderB, ladderN_succ]
    simp only [seqB, ih, ladderStepB_size]

theorem approxB_size (H t s k : Nat) (x y : Bus) (b : Nat) :
    (approxB H t s k x y b).size = approxN H t k := by
  simp only [approxB, seqB, unitB_size, subB_size, timesB_size, ladderB_size, dropB_size, approxN]

theorem incB_size (H t : Nat) (q : Bus) (b : Nat) :
    (incB H t q b).size = incN H t := by
  simp only [incB, seqB, unitB_size, addB_size, incN]

theorem repairB_size (H t : Nat) (x y q : Bus) (b : Nat) :
    (repairB H t x y q b).size = repairN H t := by
  simp only [repairB, seqB, incB_size, timesB_size, uleB_size, chooseB_size, repairN]

theorem fixedB_size (H t s k : Nat) (x y : Bus) (b : Nat) :
    (fixedB H t s k x y b).size = fixedN H t k := by
  simp only [fixedB, seqB, approxB_size, repairB_size, fixedN]

theorem adjustB_size (H t : Nat) (x y q : Bus) (b : Nat) :
    (adjustB H t x y q b).size = adjustN H t := by
  simp only [adjustB, seqB, timesB_size, subB_size, addB_size, uleB_size, incB_size, chooseB_size,
    adjustN]

theorem divPickN_succ (t k : Nat) :
    divPickN t (k+1) = divPickN t k + (divPickN t k + chooseN t) :=
  wordTreeN_succ k (chooseN t)

theorem divPickB_size (t : Nat) (test : Bus) (f : Nat → Bus) (k lo b : Nat) :
    (divPickB t test f k lo b).size = divPickN t k := by
  induction k generalizing lo b with
  | zero => simp [divPickB, pureB, divPickN]
  | succ k ih =>
    rw [divPickB, divPickN_succ]
    simp only [seqB, ih, chooseB_size]

theorem divLeadB_size (H t W : Nat) (y : Bus) (b : Nat) :
    (divLeadB H t W y b).size = divLeadN H t W := rfl

theorem divBranchB_size (H t k : Nat) (x y : Bus) (units : Nat → Bus) (test : Bus) (j b : Nat) :
    (divBranchB H t k x y units test j b).size = divBranchN H t k := by
  simp only [divBranchB, seqB, fixedB_size]
  rfl

theorem quotientB_size (W : Nat) (x y : Bus) (b : Nat) :
    (quotientB W x y b).size = quotientN W := by
  simp only [quotientB, quotientN, seqB, parB, divLeadB_size, divPickB_size]

theorem divRunB_size (W : Nat) (x y : Bus) (b : Nat) :
    (divRunB W x y b).size = divideN W := by
  simp only [divRunB, seqB, lowB_size, quotientB_size, pureB, Nat.add_zero, divideN]

theorem divideB_size (W : Nat) (x y : Bus) (b : Nat) :
    (divideB W x y b).size = divideN W := divRunB_size W x y b

theorem nearestB_size (W : Nat) (x y : Bus) (b : Nat) :
    (nearestB W x y b).size = nearestN W := by
  simp only [nearestB, seqB, divRunB_size, adjustB_size, nearestN]

#print axioms ladderB_size
#print axioms approxB_size
#print axioms fixedB_size
#print axioms divideB_size
#print axioms nearestB_size

end CCV.Sharing
