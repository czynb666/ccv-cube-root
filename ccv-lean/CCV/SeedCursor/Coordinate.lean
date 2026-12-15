import CCV.SeedCursor.CoordinateValues
import CCV.SeedCursor.QuotientLaws

namespace CCV.SeedCursor
open IndexExpr Registers

variable {v : Nat}

namespace Coordinate

/- Validity is compositional, including on branches with a zero inverse. -/
structure Formula (v : Nat) where
  code : Q v
  valid : ∀ z x, code.Valid z x

namespace Formula

def nat (a : Expr v) : Formula v := ⟨Q.ofNat a, Q.valid_ofNat a⟩
def add (a b : Formula v) : Formula v := ⟨a.code.add b.code, fun z x => (a.valid z x).add (b.valid z x)⟩
def sub (a b : Formula v) : Formula v := ⟨a.code.sub b.code, fun z x => (a.valid z x).sub (b.valid z x)⟩
def mul (a b : Formula v) : Formula v := ⟨a.code.mul b.code, fun z x => (a.valid z x).mul (b.valid z x)⟩
def inv (a : Formula v) : Formula v := ⟨a.code.inv, fun z x => (a.valid z x).inv⟩
def minus (a : Formula v) : Formula v := ⟨a.code.minus, fun z x => (a.valid z x).minus⟩
def lt (i j : Expr v) (a b : Formula v) : Formula v :=
  ⟨Q.iteLt i j a.code b.code, fun z x => Q.valid_iteLt i j (a.valid z x) (b.valid z x)⟩
def eq (i j : Expr v) (a b : Formula v) := lt i j b (lt j i b a)

variable (z : Nat) (x : Bank v) (a b : Formula v) (i j : Expr v)

def eval (a : Formula v) := a.code.eval z x
theorem eval_nat : (nat i).eval z x = (i.eval z x : Rat) := Q.eval_ofNat ..
theorem eval_add : (a.add b).eval z x = a.eval z x + b.eval z x := Q.eval_add (a.valid ..) (b.valid ..)
theorem eval_sub : (a.sub b).eval z x = a.eval z x - b.eval z x := Q.eval_sub (a.valid ..) (b.valid ..)
theorem eval_mul : (a.mul b).eval z x = a.eval z x * b.eval z x := Q.eval_mul (a.valid ..) (b.valid ..)
theorem eval_inv : a.inv.eval z x = (a.eval z x)⁻¹ := Q.eval_inv (a.valid ..)
theorem eval_minus : a.minus.eval z x = -a.eval z x := Q.eval_minus (a.valid ..)
theorem eval_lt : (lt i j a b).eval z x =
    if i.eval z x < j.eval z x then a.eval z x else b.eval z x := Q.eval_iteLt ..
theorem eval_eq : (eq i j a b).eval z x =
    if i.eval z x = j.eval z x then a.eval z x else b.eval z x := by
  simp only [eq, eval_lt]
  split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

end Formula
open Formula

def sigma (N : Expr v) : Formula v :=
  (nat N).mul ((nat 2).mul ((nat N).sub (nat 1))).inv

theorem eval_sigma (N : Expr v) (z : Nat) (x : Bank v) :
    (sigma N).eval z x = Four.sigma (N.eval z x) := by
  simp only [sigma, eval_mul, eval_inv, eval_sub, eval_nat, Four.sigma, Rat.div_def]
  rfl

def scalar (N K : Expr v) : Formula v :=
  let one := nat (v := v) 1
  let two := one.add one
  let b := lt K 6 one (lt K 9 (sigma N) (lt K 12 two.inv
    (lt K 15 two (lt K 21 one (sigma N).inv))))
  lt K 3 (nat K) (lt (K%3) 1 b (lt (K%3) 2 (b.add one) (b.add one).inv))

theorem eval_scalar (N K : Expr v) (z : Nat) (x : Bank v) :
    (scalar N K).eval z x = scalarValue (N.eval z x) (K.eval z x) := by
  simp only [scalar, eval_lt, eval_nat, eval_add, eval_inv, eval_sigma, scalarValue]
  rfl

def proj (N T I : Expr v) : Formula v :=
  ((nat 1).mul (nat 2).inv).mul
    ((Formula.eq T I (nat 1) (nat 0)).sub ((nat 1).mul (nat N).inv))

theorem eval_proj (N T I : Expr v) (z : Nat) (x : Bank v) :
    (proj N T I).eval z x = projValue (N.eval z x) (T.eval z x) (I.eval z x) := by
  simp only [proj, eval_mul, eval_inv, eval_nat, eval_sub, eval_eq, projValue, Rat.div_def]
  rfl

def pack (N C K I J : Expr v) : Formula v :=
  let one := nat (v := v) 1
  let two := one.add one
  let t := (proj N (C-1) I).add (proj N (C-1) J)
  let det := (nat 3).add (Formula.eq I J (nat 0) (sigma N))
  lt K 17 (lt C 1 (lt K 16 one two) t) (det.inv.mul (lt C 1 two t.minus))

theorem eval_pack (N C K I J : Expr v) (z : Nat) (x : Bank v) :
    (pack N C K I J).eval z x =
      packValue (N.eval z x) (C.eval z x) (K.eval z x) (I.eval z x) (J.eval z x) := by
  simp only [pack, eval_add, eval_eq, eval_lt, eval_mul, eval_inv, eval_nat, eval_minus,
    eval_sigma, eval_proj, packValue]
  rfl

def formula (N C K I J : Expr v) : Formula v :=
  Formula.eq (K/3) 5 (pack N C K I J) (lt C 1 (scalar N K) (nat 0))

theorem eval_formula (N C K I J : Expr v) (z : Nat) (x : Bank v) :
    (formula N C K I J).eval z x =
      value (N.eval z x) (C.eval z x) (K.eval z x) (I.eval z x) (J.eval z x) := by
  simp only [formula, eval_eq, eval_lt, eval_pack, eval_scalar, eval_nat, value]
  rfl

end Coordinate

def coordinate (N C K I J : Expr v) : Q v := (Coordinate.formula N C K I J).code

theorem valid_coordinate (N C K I J : Expr v) (z : Nat) (x : Bank v) :
    (coordinate N C K I J).Valid z x := (Coordinate.formula N C K I J).valid z x

theorem eval_coordinate (N C K I J : Expr v) (z : Nat) (x : Bank v) {a : Nat}
    (hn : 3 ≤ a+1) (u : Cell (a+1)) (c : Fin (a+1)) (hN : N.eval z x = a+1)
    (hc : C.eval z x = c.val) (hk : K.eval z x = u.key) (hl : u.Labels (I.eval z x) (J.eval z x)) :
    (coordinate N C K I J).eval z x = MixedSchedule.Boot.raw (some (Spin.Coordinates.encode u.mat)) c := by
  refine (Coordinate.eval_formula N C K I J z x).trans ?_
  rw [hN, hc, hk]
  exact Coordinate.value_eq (by omega) u c hl

#print axioms valid_coordinate
#print axioms eval_coordinate

end CCV.SeedCursor
