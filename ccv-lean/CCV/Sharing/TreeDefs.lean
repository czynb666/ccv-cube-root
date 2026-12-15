import CCV.Sharing.ArithDefs
import CCV.Words.Gates

namespace CCV.Sharing
open Words

/-- Postorder allocation. Leaves are aliases, including the shared neutral bus. -/
def wordTreeB (join : Bus → Bus → Build Bus) (empty : Bus) :
    Nat → Nat → (Nat → Bus) → Build Bus
  | 0, n, f => pureB (if n = 0 then empty else f 0)
  | t+1, n, f =>
    let l := min n (2^t)
    seqB (wordTreeB join empty t l f) fun x =>
    seqB (wordTreeB join empty t (n-l) (fun i => f (l+i))) fun y =>
    join x y

def wordTreeN (t m : Nat) := (2^t - 1) * m

def treeLitB (c : Bool) : Build Nat := patch 0 (.lit c) (fun _ => 0)

def sumTreeB (H t w n : Nat) (f : Nat → Bus) : Build Bus :=
  seqB (treeLitB false) fun z => wordTreeB (addB H w) (fun _ => z) t n f

def sumTreeN (H t w : Nat) := 1 + wordTreeN t (addN H w)
def sumTreeD (H t : Nat) := t * addD H

/-- One AND per input bit. Positions outside the shifted window alias `z`. -/
def partialRowB (w i : Nat) (x : Bus) (y z : Nat) : Build Bus := fun b =>
  ⟨w, fun j => .bin .and (x j) y,
    fun j => if j < i+w then (if i ≤ j then b + (j-i) else z) else z⟩

def shiftedPartialB (w i : Nat) (x y : Bus) : Build Bus :=
  seqB (treeLitB false) fun z => partialRowB w i x (y i) z

def shiftedPartialN (w : Nat) := 1+w
def shiftedPartialD := 1

/-- The carry tree height `H` and partial-product tree height `h` may differ. -/
def mulWordB (H h w : Nat) (x y : Bus) : Build Bus :=
  seqB (parB w (shiftedPartialN w) (fun i => shiftedPartialB w i x y))
    (sumTreeB H h (2*w) w)

def mulWordN (H h w : Nat) := w * shiftedPartialN w + sumTreeN H h (2*w)
def mulWordD (H h : Nat) := shiftedPartialD + sumTreeD H h

def timesB (H w : Nat) (x y : Bus) : Build Bus := mulWordB H H w x y
def timesN (H w : Nat) := mulWordN H H w
def timesD (H : Nat) := mulWordD H H

theorem wordTreeN_succ (t m : Nat) :
    wordTreeN (t+1) m = wordTreeN t m + (wordTreeN t m + m) := by
  have e : 2^(t+1) - 1 = 2^t - 1 + (2^t - 1 + 1) := by
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos t
    omega
  simp only [wordTreeN, e, Nat.add_mul, Nat.one_mul]

theorem wordTreeB_size {join : Bus → Bus → Build Bus} {m : Nat}
    (sz : ∀ x y b, (join x y b).size = m) (e : Bus) (t n : Nat) (f : Nat → Bus) (b : Nat) :
    (wordTreeB join e t n f b).size = wordTreeN t m := by
  induction t generalizing n f b with
  | zero => simp [wordTreeB, pureB, wordTreeN]
  | succ t ih =>
    rw [wordTreeB, wordTreeN_succ]
    simp only [seqB, ih, sz]

@[simp] theorem sumTreeB_size (H t w n : Nat) (f : Nat → Bus) (b : Nat) :
    (sumTreeB H t w n f b).size = sumTreeN H t w :=
  congrArg (1 + ·) (wordTreeB_size (join := addB H w) (m := addN H w)
    (addB_size H w) (fun _ => b) t n f (b+1))

@[simp] theorem shiftedPartialB_size (w i : Nat) (x y : Bus) (b : Nat) :
    (shiftedPartialB w i x y b).size = shiftedPartialN w := rfl

@[simp] theorem mulWordB_size (H h w : Nat) (x y : Bus) (b : Nat) :
    (mulWordB H h w x y b).size = mulWordN H h w := by
  simp only [mulWordB, seqB, sumTreeB_size, parB, mulWordN]

@[simp] theorem timesB_size (H w : Nat) (x y : Bus) (b : Nat) :
    (timesB H w x y b).size = timesN H w := mulWordB_size H H w x y b

#print axioms wordTreeB_size
#print axioms timesB_size

end CCV.Sharing
