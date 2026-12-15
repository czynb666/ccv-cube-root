import CCV.MixedDigits.Layer
import CCV.MixedDigits.ControlFields

namespace CCV.MixedDigits.Path
open IndexExpr Control

variable {n v z : Nat} {s : Registers.Bank v}

/-- The same full n-ary layout as `Term.emit`; low path digit first. -/
def walk (x : Term n) : Nat → Nat → Term n
  | 0, _ => x
  | d+1, p => walk (x.child (p%n)) d (p/n)

def opcode : Term n → Nat
  | .zero => 0
  | .one => 1
  | .dim => 2
  | .scale => 3
  | .neg _ => 4
  | .inv _ => 5
  | .add .. => 6
  | .mul .. => 7
  | .sum _ => 8

/-- A symbolic path reader takes expressions for n, depth and packed path. -/
abbrev Sym (v : Nat) := Expr v → Expr v → Expr v → Expr v

def Reads (z : Nat) (s : Registers.Bank v) (e : Sym v) (x : Term n) :=
  ∀ N D p, N.eval z s = n → (e N D p).eval z s = opcode (walk x (D.eval z s) (p.eval z s))

def branch (a b : Expr v) (x y : Sym v) : Sym v := fun N D p =>
  .iteLt a b (x N D p) (y N D p)

def same (a b : Expr v) (x y : Sym v) : Sym v := fun N D p =>
  eqE a b (x N D p) (y N D p)

variable {e f : Sym v} {x y : Term n}

theorem by_lt {a b : Expr v} (h : a.eval z s < b.eval z s → Reads z s e x)
    (k : ¬ a.eval z s < b.eval z s → Reads z s f x) : Reads z s (branch a b e f) x := by
  intro N D p hN
  rw [branch, Expr.eval]
  split
  · exact h ‹_› _ _ _ hN
  · exact k ‹_› _ _ _ hN

theorem by_eq {a b : Expr v} (h : a.eval z s = b.eval z s → Reads z s e x)
    (k : ¬ a.eval z s = b.eval z s → Reads z s f x) : Reads z s (same a b e f) x := by
  intro N D p hN
  rw [same, eval_eqE]
  split
  · exact h ‹_› _ _ _ hN
  · exact k ‹_› _ _ _ hN

def atom (a : Nat) : Sym v := fun _ D _ => .iteLt D 1 (.lit a) 0

private theorem zero_walk (d p : Nat) : walk (Term.zero : Term n) d p = .zero := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih => exact ih _

private theorem leaf {a : Nat} (h : a = opcode x) (hc : ∀ i, x.child i = .zero) :
    Reads z s (atom a) x := by
  intro N D p hN
  change (if D.eval z s < 1 then a else 0) = _
  cases D.eval z s with
  | zero => exact h
  | succ d => rw [walk, hc, zero_walk, ite_eq_right (by omega)]; rfl

theorem zero : Reads z s (atom 0) (Term.zero : Term n) := leaf rfl (fun _ => rfl)
theorem one : Reads z s (atom 1) (Term.one : Term n) := leaf rfl (fun _ => rfl)
theorem dim : Reads z s (atom 2) (Term.dim : Term n) := leaf rfl (fun _ => rfl)
theorem scale : Reads z s (atom 3) (Term.scale : Term n) := leaf rfl (fun _ => rfl)

def node (a : Nat) (children : Expr v → Sym v) : Sym v := fun N D p =>
  .iteLt D 1 (.lit a) (children (p%N) N (D-1) (p/N))

variable {k : Nat} {u w : Term (k+1)}

theorem node_ok {a : Nat} {f : Expr v → Sym v} (ha : a = opcode u)
    (hf : ∀ i : Expr v, i.eval z s < k+1 → Reads z s (f i) (u.child (i.eval z s))) :
    Reads z s (node a f) u := by
  intro N D p hN
  change (if D.eval z s < 1 then a else (f (p%N) N (D-1) (p/N)).eval z s) = _
  have hi : (p%N).eval z s < k+1 := hN ▸ Nat.mod_lt (p.eval z s) (show 0 < N.eval z s by omega)
  rw [hf _ hi _ _ _ hN]
  change (if D.eval z s < 1 then a else opcode (walk (u.child (p.eval z s % N.eval z s))
    (D.eval z s - 1) (p.eval z s / N.eval z s))) = _
  rw [hN]
  cases D.eval z s with
  | zero => exact ha
  | succ d => rw [ite_eq_right (by omega), walk, Nat.add_sub_cancel]

def neg (e : Sym v) := node 4 (fun _ => e)
def inv (e : Sym v) := node 5 (fun _ => e)
def add (e f : Sym v) := node 6 (fun i => same i 0 e f)
def mul (e f : Sym v) := node 7 (fun i => same i 0 e f)
def sub (e f : Sym v) := add e (neg f)
def div (e f : Sym v) := mul e (inv f)

theorem Reads.neg (h : Reads z s e u) : Reads z s (neg e) (.neg u) := node_ok rfl (fun _ _ => h)
theorem Reads.inv (h : Reads z s e u) : Reads z s (inv e) (.inv u) := node_ok rfl (fun _ _ => h)

theorem Reads.add (h : Reads z s e u) (g : Reads z s f w) : Reads z s (add e f) (.add u w) := by
  refine node_ok rfl ?_
  intro i _
  apply by_eq
  · intro hi; rw [Term.child, ite_eq_left (show i.eval z s = 0 from hi)]; exact h
  · intro hi; rw [Term.child, ite_eq_right (show i.eval z s ≠ 0 from hi)]; exact g

theorem Reads.mul (h : Reads z s e u) (g : Reads z s f w) : Reads z s (mul e f) (.mul u w) := by
  refine node_ok rfl ?_
  intro i _
  apply by_eq
  · intro hi; rw [Term.child, ite_eq_left (show i.eval z s = 0 from hi)]; exact h
  · intro hi; rw [Term.child, ite_eq_right (show i.eval z s ≠ 0 from hi)]; exact g

theorem Reads.sub (h : Reads z s e u) (g : Reads z s f w) : Reads z s (sub e f) (.sub u w) := h.add g.neg
theorem Reads.div (h : Reads z s e u) (g : Reads z s f w) : Reads z s (div e f) (.div u w) := h.mul g.inv

def Vec (v : Nat) := Expr v → Sym v
def All (z : Nat) (s : Registers.Bank v) (f : Vec v) (x : Fin (k+1) → Term (k+1)) :=
  ∀ i : Expr v, ∀ hi : i.eval z s < k+1, Reads z s (f i) (x ⟨_,hi⟩)

def dot (f g : Vec v) := mul (div (atom 2) (sub (atom 2) (atom 1)))
  (node 8 (fun i => mul (f i) (g i)))

theorem All.dot {f g : Vec v} {x y : Fin (k+1) → Term (k+1)} (hf : All z s f x) (hg : All z s g y) :
    Reads z s (dot f g) (.dot x y) := by
  refine Reads.mul (Reads.div dim (Reads.sub dim one)) (node_ok rfl ?_)
  intro i hi
  rw [Term.child, dite_eq_left hi]
  exact (hf i hi).mul (hg i hi)

#print axioms node_ok
#print axioms All.dot
end CCV.MixedDigits.Path
