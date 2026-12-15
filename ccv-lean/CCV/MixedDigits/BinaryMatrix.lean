import CCV.MixedDigits.Common

namespace CCV.MixedDigits
open MixedCoefficients

/-- All vector coordinates are retained until the final output selection. -/
structure BMat (n : Nat) where
  a : Term n
  z : Fin n → Term n

namespace BMat
variable {n k j h H : Nat} {X Y : BMat n} {s : Term n}

def eval (j : Nat) (X : BMat n) : FMat n := ⟨X.a.eval j, fun i => (X.z i).eval j⟩

def scalar (s : Term n) : BMat n := ⟨s, fun _ => .zero⟩
def add (X Y : BMat n) : BMat n := ⟨.add X.a Y.a, fun i => .add (X.z i) (Y.z i)⟩
def sub (X Y : BMat n) : BMat n := ⟨.sub X.a Y.a, fun i => .sub (X.z i) (Y.z i)⟩
def scl (s : Term n) (X : BMat n) : BMat n := ⟨.mul s X.a, fun i => .mul s (X.z i)⟩
def hat (X : BMat n) : BMat n := ⟨X.a, fun i => .neg (X.z i)⟩
def det (X : BMat n) : Term n := .sub (.mul X.a X.a) (.dot X.z X.z)
def inv (X : BMat n) : BMat n := scl (.inv X.det) X.hat
def coord (X : BMat (k+1)) : Nat → Term (k+1)
  | 0 => X.a
  | c+1 => if h : c < k then X.z (Fin.castSucc (⟨c,h⟩ : Fin k)) else .zero

theorem eval_scalar (j : Nat) (s : Term n) : (scalar s).eval j = mscalar (s.eval j) := rfl
theorem eval_add (j : Nat) (X Y : BMat n) : (add X Y).eval j = madd (X.eval j) (Y.eval j) := rfl
theorem eval_sub (j : Nat) (X Y : BMat n) : (sub X Y).eval j = msub (X.eval j) (Y.eval j) := rfl
theorem eval_scl (j : Nat) (s : Term n) (X : BMat n) :
    (scl s X).eval j = mscl (s.eval j) (X.eval j) := rfl
theorem eval_det (j : Nat) (X : BMat n) : X.det.eval j = mdet (X.eval j) := rfl
theorem eval_inv (j : Nat) (X : BMat n) : X.inv.eval j = minv (X.eval j) := rfl
theorem eval_coord (j : Nat) (X : BMat (k+1)) (c : Nat) :
    (X.coord c).eval j = mcoord (X.eval j) c := by
  cases c with
  | zero => rfl
  | succ c => simp only [coord, mcoord]; split <;> rfl

structure Valid (j h : Nat) (X : BMat n) : Prop where
  a : Term.Valid j h X.a
  z : ∀ i, Term.Valid j h (X.z i)

theorem Valid.mono (hx : Valid j h X) (hle : h ≤ H) : Valid j H X :=
  ⟨hx.a.mono hle, fun i => (hx.z i).mono hle⟩

theorem Valid.scalar (hs : Term.Valid j h s) : Valid j h (scalar s) := ⟨hs, fun _ => .zero⟩

theorem Valid.add (hx : Valid j h X) (hy : Valid j h Y) : Valid j (h+1) (add X Y) :=
  ⟨.add hx.a hy.a, fun i => .add (hx.z i) (hy.z i)⟩

theorem Valid.sub (hx : Valid j h X) (hy : Valid j h Y) : Valid j (h+2) (sub X Y) :=
  ⟨.add (hx.a.mono (Nat.le_succ h)) (.neg hy.a),
   fun i => .add ((hx.z i).mono (Nat.le_succ h)) (.neg (hy.z i))⟩

theorem Valid.scl (hx : Valid j h X) (hs : Term.Valid j h s) : Valid j (h+1) (scl s X) :=
  ⟨.mul hs hx.a, fun i => .mul hs (hx.z i)⟩

theorem Valid.hat (hx : Valid j h X) : Valid j (h+1) (hat X) :=
  ⟨hx.a.mono (Nat.le_succ h), fun i => .neg (hx.z i)⟩

theorem Valid.det (hx : Valid j h X) (hn : 3 ≤ n) : Term.Valid j (h+7) X.det :=
  .add (.mul (hx.a.mono (by omega)) (hx.a.mono (by omega))) (.neg (Term.valid_dot hn hx.z hx.z))

theorem Valid.inv (hx : Valid j h X) (hn : 3 ≤ n) (hp : 0 < (mdet (X.eval j)).num) :
    Valid j (h+9) X.inv :=
  (hx.hat.mono (H := h+8) (by omega)).scl (.inv (hx.det hn) (by rw [eval_det]; exact hp))

theorem Valid.coord {X : BMat (k+1)} (hx : Valid j h X) (c : Nat) :
    Term.Valid j h (X.coord c) := by
  cases c with
  | zero => exact hx.a
  | succ c =>
    rw [BMat.coord]
    split
    · exact hx.z _
    · exact .zero

#print axioms eval_inv
#print axioms Valid.inv

end BMat
end CCV.MixedDigits
