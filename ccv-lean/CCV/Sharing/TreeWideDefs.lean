import CCV.Sharing.TreeDefs
import CCV.Words.ProductsPow

namespace CCV.Sharing
open Words

/-- Truncation or widening by aliases. The caller supplies the zero gate. -/
def treeLow (w z : Nat) (x : Bus) : Bus := fun j => if j < w then x j else z

def treeUnit (z o k : Nat) : Bus := fun j => if j = k then o else z

def sumWideB (H t w n : Nat) (f : Nat → Bus) : Build Bus :=
  seqB (treeLitB false) fun z =>
  wordTreeB (addB H (w+t)) (fun _ => z) t n (fun i => treeLow w z (f i))

def sumWideN (H t w : Nat) := sumTreeN H t (w+t)
def sumWideD (H t : Nat) := sumTreeD H t

def dotWordB (H h t w n : Nat) (x y : Nat → Bus) : Build Bus :=
  seqB (parB n (mulWordN H h w) (fun i => mulWordB H h w (x i) (y i)))
    (sumWideB H t (2*w) n)

def dotWordN (H h t w n : Nat) := n * mulWordN H h w + sumWideN H t (2*w)
def dotWordD (H h t : Nat) := mulWordD H h + sumWideD H t

/-- Two literals suffice for every neutral leaf, zero extension and constant base. -/
def prodLitsB (H h t w n : Nat) (f : Nat → Nat → Nat → Bus) : Build Bus :=
  seqB (treeLitB false) fun z =>
  seqB (treeLitB true) fun o =>
  wordTreeB (mulWordB H h w) (treeUnit z o 0) t n (f z o)

def prodTreeN (H h t w : Nat) := 2 + wordTreeN t (mulWordN H h w)
def prodTreeD (H h t : Nat) := t * mulWordD H h

def prodTreeB (H h t w n : Nat) (f : Nat → Bus) : Build Bus :=
  prodLitsB H h t w n (fun _ _ => f)

def prodWideB (H h t u w n : Nat) (f : Nat → Bus) : Build Bus :=
  prodLitsB H h t u n (fun z _ i => treeLow w z (f i))

def prodWideN (H h t u : Nat) := prodTreeN H h t u
def prodWideD (H h t : Nat) := prodTreeD H h t

/-- The four-bit base is fixed; the power is computed by the gates. -/
def scalePowerB (j : Nat) (c : Bool) : Build Bus :=
  let H := scaleHeight j
  prodLitsB H H H (4*j+1) j (fun z o _ => treeLow 4 z
    (fun i => if i = 0 then (if c then o else z) else treeUnit z o 3 i))

def scalePowerN (j : Nat) :=
  let H := scaleHeight j
  prodTreeN H H H (4*j+1)

def scalePowerD (j : Nat) :=
  let H := scaleHeight j
  prodTreeD H H H

@[simp] theorem sumWideB_size (H t w n : Nat) (f : Nat → Bus) (b : Nat) :
    (sumWideB H t w n f b).size = sumWideN H t w :=
  congrArg (1 + ·) (wordTreeB_size (addB_size H (w+t)) (fun _ => b) t n
    (fun i => treeLow w b (f i)) (b+1))

@[simp] theorem dotWordB_size (H h t w n : Nat) (x y : Nat → Bus) (b : Nat) :
    (dotWordB H h t w n x y b).size = dotWordN H h t w n := by
  simp only [dotWordB, seqB, sumWideB_size, parB, dotWordN]

theorem prodLitsB_size (H h t w n : Nat) (f : Nat → Nat → Nat → Bus) (b : Nat) :
    (prodLitsB H h t w n f b).size = prodTreeN H h t w := by
  rw [prodTreeN, Nat.add_assoc 1 1]
  exact congrArg (fun k => 1 + (1 + k)) (wordTreeB_size (mulWordB_size H h w)
    (treeUnit b (b+1) 0) t n (f b (b+1)) (b+2))

@[simp] theorem prodTreeB_size (H h t w n : Nat) (f : Nat → Bus) (b : Nat) :
    (prodTreeB H h t w n f b).size = prodTreeN H h t w :=
  prodLitsB_size H h t w n (fun _ _ => f) b

@[simp] theorem prodWideB_size (H h t u w n : Nat) (f : Nat → Bus) (b : Nat) :
    (prodWideB H h t u w n f b).size = prodWideN H h t u :=
  prodLitsB_size H h t u n (fun z _ i => treeLow w z (f i)) b

@[simp] theorem scalePowerB_size (j : Nat) (c : Bool) (b : Nat) :
    (scalePowerB j c b).size = scalePowerN j := by
  simp only [scalePowerB, prodLitsB_size, scalePowerN]

#print axioms dotWordB_size
#print axioms prodTreeB_size
#print axioms scalePowerB_size

end CCV.Sharing
