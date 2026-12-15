import CCV.RowCursor.Flow

namespace CCV.RowCursor.Stack
open IndexExpr Registers

variable {α : Type} {n k d z r : Nat}

def join (x : Fin n → α) (y : Fin k → α) (i : Fin (n+k)) : α :=
  if h : i.val < n then x ⟨i.val,h⟩ else y ⟨i.val-n, by omega⟩

def left (n k : Nat) : Vec (n+k) n := fun i => .var ⟨i.val, by omega⟩
def right (n k : Nat) : Vec (n+k) k := fun i => .var ⟨n+i.val, by omega⟩

theorem read_join (x : Vec d n) (y : Vec d k) (z : Nat) (s : Bank d) :
    Vec.read (join x y) z s = join (Vec.read x z s) (Vec.read y z s) := by
  funext i
  unfold Vec.read join
  split <;> rfl

theorem read_left (x : Bank n) (y : Bank k) : Vec.read (left n k) z (join x y) = x := by
  funext i
  change (if h : i.val < n then x ⟨i.val,h⟩ else _) = x i
  rw [dite_eq_left i.isLt]

theorem read_right (x : Bank n) (y : Bank k) : Vec.read (right n k) z (join x y) = y := by
  funext i
  unfold Vec.read right
  rw [Expr.eval, join]
  simp only [Nat.not_lt.mpr (Nat.le_add_right n i.val), dite_false, Nat.add_sub_cancel_left]

theorem fits_join {x : Bank n} {y : Bank k} (hx : FitsAt z r x) (hy : FitsAt z r y) :
    FitsAt z r (join x y) := by
  intro i
  unfold join
  split
  · exact hx _
  · exact hy _

/-- Four live coordinates precede the immutable outer environment and
    any recursive arguments. On exit the first cell becomes the leaf key. -/
def pack (x : Fin n → α) (a c b j : α) : Fin (n+4) → α :=
  Fin.cases a (Fin.cases c (Fin.cases b (Fin.cases j x)))

def tail (n : Nat) : Vec (n+4) n := fun i => .var i.succ.succ.succ.succ
def key (n : Nat) : Expr (n+4) := .var 0
def cells (n : Nat) : Expr (n+4) := .var 1
def base (n : Nat) : Expr (n+4) := .var 2
def pos (n : Nat) : Expr (n+4) := .var 3

theorem read_pack (x : Vec d n) (a c b j : Expr d) (z : Nat) (s : Bank d) :
    Vec.read (pack x a c b j) z s =
      pack (Vec.read x z s) (a.eval z s) (c.eval z s) (b.eval z s) (j.eval z s) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl

theorem read_tail (x : Bank n) (a c b j : Nat) : Vec.read (tail n) z (pack x a c b j) = x := rfl

theorem fits_pack {x : Bank n} {a c b j : Nat} (hx : FitsAt z r x) (ha : a < (z+2)^r)
    (hc : c < (z+2)^r) (hb : b+j < (z+2)^r) : FitsAt z r (pack x a c b j) := by
  intro i
  cases i using Fin.cases with
  | zero => exact ha
  | succ i => cases i using Fin.cases with
    | zero => exact hc
    | succ i => cases i using Fin.cases with
      | zero => exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb
      | succ i => cases i using Fin.cases with
        | zero => exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hb
        | succ i => exact hx i

def env (n k : Nat) := Vec.comp (left n k) (tail (n+k))
def args (n k : Nat) := Vec.comp (right n k) (tail (n+k))

theorem read_env (x : Bank n) (y : Bank k) (a c b j : Nat) :
    Vec.read (env n k) z (pack (join x y) a c b j) = x := by
  rw [env, Vec.read_comp, read_tail, read_left]

theorem read_args (x : Bank n) (y : Bank k) (a c b j : Nat) :
    Vec.read (args n k) z (pack (join x y) a c b j) = y := by
  rw [args, Vec.read_comp, read_tail, read_right]

theorem eval_env (e : Expr n) (x : Bank n) (y : Bank k) (a c b j : Nat) :
    (e.subst (env n k)).eval z (pack (join x y) a c b j) = e.eval z x := by
  rw [Expr.eval_subst]
  exact congrArg (fun s => e.eval z s) (read_env x y a c b j)

theorem eval_args (e : Expr k) (x : Bank n) (y : Bank k) (a c b j : Nat) :
    (e.subst (args n k)).eval z (pack (join x y) a c b j) = e.eval z y := by
  rw [Expr.eval_subst]
  exact congrArg (fun s => e.eval z s) (read_args x y a c b j)

#print axioms read_env
#print axioms read_args

end CCV.RowCursor.Stack
