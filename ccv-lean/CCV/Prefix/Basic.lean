import Init

namespace CCV.Prefix

/-- Maximum sum of at most `i` entries; missing entries carry value zero. -/
def top : List Nat → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | x :: xs, i + 1 => max (top xs (i + 1)) (x + top xs i)

@[simp] theorem top_nil (i : Nat) : top [] i = 0 := by simp [top]

@[simp] theorem top_zero (xs : List Nat) : top xs 0 = 0 := by cases xs <;> simp [top]

theorem top_cons (x : Nat) (xs : List Nat) (i : Nat) :
    top (x :: xs) (i + 1) = max (top xs (i + 1)) (x + top xs i) := by
  simp [top]

def rank (xs : List Nat) (i : Nat) := top xs i - top xs (i - 1)

def gap (xs : List Nat) (i : Nat) := rank xs i - rank xs (i + 1)

def update (H : Nat → Nat) (xs : List Nat) (i : Nat) := max (H i) (top xs i)

def rise (H : Nat → Nat) (xs : List Nat) (i : Nat) := update H xs i - H i

/-- Sum over positive ranks up to and including `n`. -/
def psum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => psum f n + f (n + 1)

def energy (H : Nat → Nat) (xs : List Nat) (p n : Nat) :=
  psum (fun i => rise H xs i * gap xs i ^ p) n

end CCV.Prefix
