import CCV.Pressure.Base

namespace CCV.Pressure.Matrix

open Lean.Grind

abbrev Mat (n : Nat) (K : Type) := Fin n → Fin n → K

/-- The diagonal subalgebra suffices for the all-top network. Its entries
    are matrices in the same space as arbitrary (non-diagonal) probes. -/
structure Diag (n : Nat) (K : Type) [Field K] where
  entry : Mat n K
  off : ∀ i j, i ≠ j → entry i j = 0

variable {K : Type} [Field K] {n : Nat}

private def sumOn (f : Fin n → K) : List (Fin n) → K
  | [] => 0
  | k :: ks => f k + sumOn f ks

def mul (A B : Mat n K) : Mat n K := fun i j =>
  sumOn (fun k => A i k * B k j) (List.finRange n)

private theorem sum_single (f : Fin n → K) (i : Fin n) (h : ∀ k, i ≠ k → f k = 0) :
    sumOn f (List.finRange n) = f i := by
  suffices ∀ ks : List (Fin n), ks.Nodup → sumOn f ks = if i ∈ ks then f i else 0 by
    rw [this _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange i)]
  intro ks
  induction ks with
  | nil => simp [sumOn]
  | cons j js ih =>
    intro hn
    obtain ⟨hj, hjs⟩ := List.nodup_cons.mp hn
    rw [sumOn, ih hjs]
    by_cases he : i = j
    · subst j; simp [hj, Semiring.add_zero]
    · simp [h j he, he]; grind

theorem mul_diag_left (A : Diag n K) (B : Mat n K) (i j : Fin n) :
    mul A.entry B i j = A.entry i i * B i j := by
  apply sum_single _ i
  intro k hk
  rw [A.off i k hk, Semiring.zero_mul]

theorem Diag.ext {A B : Diag n K} (h : ∀ i, A.entry i i = B.entry i i) : A = B := by
  have he : A.entry = B.entry := by
    funext i j
    by_cases hij : i = j
    · subst j; exact h i
    · rw [A.off i j hij, B.off i j hij]
  cases A; cases B; cases he; rfl

def diag (a : Fin n → K) : Diag n K where
  entry i j := if i = j then a i else 0
  off _ _ h := ite_eq_right h

def eye (n : Nat) (x : K) : Diag n K := diag (fun _ => x)

theorem eye_entry (x : K) (i : Fin n) : (eye n x).entry i i = x := ite_eq_left rfl

theorem compress_eye (E : Mat n K) (he : mul E E = E) (x : K) (i j : Fin n) :
    mul E (mul (eye n x).entry E) i j = x * E i j := by
  have hs : mul (eye n x).entry E = fun a b => x * E a b := by
    funext a b; rw [mul_diag_left, eye_entry]
  suffices mul E (mul (eye n x).entry E) i j = x * mul E E i j by rw [this, he]
  rw [hs, mul, mul]
  induction List.finRange n with
  | nil => rw [sumOn, sumOn, Semiring.mul_zero]
  | cons k ks ih => simp only [sumOn, ih]; grind

def add (A B : Diag n K) : Diag n K where
  entry i j := A.entry i j + B.entry i j
  off i j h := by rw [A.off i j h, B.off i j h, Semiring.add_zero]

def sub (A B : Diag n K) : Diag n K where
  entry i j := A.entry i j - B.entry i j
  off i j h := by rw [A.off i j h, B.off i j h]; grind

def scale (s : K) (A : Diag n K) : Diag n K where
  entry i j := s * A.entry i j
  off i j h := by rw [A.off i j h, Semiring.mul_zero]

def inv (A : Diag n K) : Diag n K := diag fun i => (A.entry i i)⁻¹

theorem inv_entry (A : Diag n K) (i : Fin n) :
    (inv A).entry i i = (A.entry i i)⁻¹ := ite_eq_left rfl

/-- Reciprocal diagonal entries solve both matrix equations, using the
    full row-by-column product, not an entrywise product. -/
theorem inv_correct (A : Diag n K) (h : ∀ i, A.entry i i ≠ 0) :
    mul A.entry (inv A).entry = (eye n (1 : K)).entry ∧
    mul (inv A).entry A.entry = (eye n (1 : K)).entry := by
  constructor <;> funext i j <;> rw [mul_diag_left] <;> by_cases hij : i = j
  · subst j; rw [inv_entry, eye_entry, Field.mul_inv_cancel (h i)]
  · rw [(inv A).off i j hij, Semiring.mul_zero, (eye n (1 : K)).off i j hij]
  · subst j; rw [inv_entry, eye_entry, CommSemiring.mul_comm, Field.mul_inv_cancel (h i)]
  · rw [A.off i j hij, Semiring.mul_zero, (eye n (1 : K)).off i j hij]

theorem add_eye (x y : K) : add (eye n x) (eye n y) = eye n (x + y) := by
  apply Diag.ext; intro i; simp only [add, eye_entry]

theorem sub_eye (x y : K) : sub (eye n x) (eye n y) = eye n (x - y) := by
  apply Diag.ext; intro i; simp only [sub, eye_entry]

theorem scale_eye (x y : K) : scale x (eye n y) = eye n (x * y) := by
  apply Diag.ext; intro i; simp only [scale, eye_entry]

theorem inv_eye (x : K) : inv (eye n x) = eye n x⁻¹ := by
  apply Diag.ext; intro i; rw [inv_entry, eye_entry, eye_entry]

def seed (R : K) (S : Diag n K) := add (scale R S) (scale R⁻¹ (sub (eye n 1) S))

theorem seed_top (R : K) : seed R (eye n 1) = eye n R := by
  rw [seed, sub_eye, scale_eye, scale_eye, add_eye]
  congr 1; grind

def raw : Ops (Diag n K) where
  meet A B := inv (add (inv A) (inv B))
  join := add

/-- The normalization uses *the same* raw output at the two local identities. -/
def lc (f : Diag n K → Diag n K → Diag n K) :=
  let I := eye n (1 : K)
  sub I (inv (add (f I I) I))

def correct (R : K) (f : Diag n K → Diag n K → Diag n K) (A B : Diag n K) :=
  inv (add (inv (add (f A B) (scale R⁻¹ (eye n 1)))) (scale R⁻¹ (lc f)))

def ops (n : Nat) (R : K) : Ops (Diag n K) where
  meet := correct R raw.meet
  join := correct R raw.join

def readout (A : Diag n K) := inv (add (eye n 1) (inv A))

theorem readout_eye (x : K) : readout (eye n x) = eye n (decode x) := by
  rw [readout, inv_eye, add_eye, inv_eye, decode]

#print axioms inv_correct
#print axioms seed_top
#print axioms readout_eye

end CCV.Pressure.Matrix
