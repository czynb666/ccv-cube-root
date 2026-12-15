import CCV.MixedDigits.PathOps

namespace CCV.MixedDigits.Path
open IndexExpr
open MixedTensor (start)
open Control.ShortCode (hit eval_hit)

variable {v k z : Nat} {s : Registers.Bank v} {K a b x y : Expr v}

def mask (w K t a r : Expr v) (h : Sym v) := same (hit w (K+1) t a r) 1 h (atom 0)

private theorem cap_hit (w k t a r : Nat) :
    (start w k t (min a (r+1)) ≤ r ∧ r < start w k t (min a (r+1)) + (k+1)) ↔
    (start w k t a ≤ r ∧ r < start w k t a + (k+1)) := by
  rcases Nat.le_total a (r+1) with h | h
  · rw [Nat.min_eq_left h]
  rw [Nat.min_eq_right h]
  have ha : a ≤ a*(k+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  have hr : r+1 ≤ (r+1)*(k+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  unfold start; omega

theorem mask_ok {u : Sym v} {X : Term (k+1)} {p : Nat} (hk : K.eval z s = k)
    (w t r : Expr v) (ha : a.eval z s = min p (r.eval z s + 1)) (hu : Reads z s u X) :
    Reads z s (mask w K t a r u)
      (if start (w.eval z s) k (t.eval z s) p ≤ r.eval z s ∧
          r.eval z s < start (w.eval z s) k (t.eval z s) p + (k+1) then X else .zero) := by
  have h : (hit w (K+1) t a r).eval z s = (1 : Expr v).eval z s ↔
      start (w.eval z s) k (t.eval z s) p ≤ r.eval z s ∧
      r.eval z s < start (w.eval z s) k (t.eval z s) p + (k+1) := by
    rw [← cap_hit, eval_hit, ha, show (K+1).eval z s = k+1 from congrArg Nat.succ hk]
    unfold start
    dsimp only
    split <;> simp_all only [Expr.eval, Nat.zero_ne_one, iff_self, and_self]
  exact by_eq (fun he => by rw [ite_eq_left (h.mp he)]; exact hu)
    (fun he => by rw [ite_eq_right (mt h.mpr he)]; exact zero)

def binary (tag : Nat) (K w t c r a b x y : Expr v) : Sym v :=
  let H := Matrix.basis K r
  let Z := Matrix.scalar (atom 0)
  add (mask w K t a r ((Matrix.binary x y H Z tag).coord K c))
      (mask w K t b r ((Matrix.binary x y Z H tag).coord K c))

theorem binary_term (hk : K.eval z s = k) (w t c r : Expr v) (o : Lift.Mixed.Binary (k+1))
    {p q : Nat} (ha : a.eval z s = min p (r.eval z s+1)) (hb : b.eval z s = min q (r.eval z s+1))
    (hx : x.eval z s = (binaryLabel o).left) (hy : y.eval z s = (binaryLabel o).right) :
    Reads z s (binary (binaryLabel o).tag K w t c r a b x y)
      (binTerm o (w.eval z s) (t.eval z s) p q (c.eval z s) (r.eval z s)) := by
  have h := basis_ok hk r
  have hh := Matches.scalar (zero (n := k+1) (z := z) (s := s))
  exact Reads.add (mask_ok hk w t r ha ((binary_ok h hh o hx hy).coord hk))
    (mask_ok hk w t r hb ((binary_ok hh h o hx hy).coord hk))

def row (K w t c r a b x y : Expr v) (tag : Nat) : Sym v :=
  if tag = 0 then atom 0 else
  if tag = 1 then same c 0 (same t 0 (atom 3) (atom 0)) (atom 0) else
  if tag = 2 then same c 0
    (mul (inv (atom 3)) (same ((t+1)%2) 0 (atom 1) (neg (atom 1)))) (atom 0) else
  if tag < 7 then mask w K t a r (unary tag K c r x y)
  else binary tag K w t c r a b x y

private theorem reads_if {e f : Sym v} {X Y : Term (k+1)} (a b : Expr v)
    (h : Reads z s e X) (g : Reads z s f Y) :
    Reads z s (same a b e f) (if a.eval z s = b.eval z s then X else Y) :=
  by_eq (fun he => by rw [ite_eq_left he]; exact h) (fun he => by rw [ite_eq_right he]; exact g)

theorem source_term (K w t c r a b x y : Expr v) (o : Lift.Mixed.Source) :
    Reads z s (row K w t c r a b x y (match o with | .high => 1 | .low => 2))
      (srcTerm (k := k) o (t.eval z s) (c.eval z s)) := by
  cases o with
  | high => exact reads_if c 0 (reads_if t 0 scale zero) zero
  | low => exact reads_if c 0 (Reads.mul (Reads.inv scale)
      (reads_if ((t+1)%2) 0 one (Reads.neg one))) zero

theorem unary_row (hk : K.eval z s = k) (w t c r : Expr v) (o : Lift.Mixed.Linear (k+1))
    {p : Nat} (ha : a.eval z s = min p (r.eval z s+1))
    (hx : x.eval z s = (unaryLabel (r.eval z s) o).left)
    (hy : y.eval z s = (unaryLabel (r.eval z s) o).right) :
    Reads z s (row K w t c r a b x y (unaryLabel (r.eval z s) o).tag)
      (unTerm o (w.eval z s) (t.eval z s) p (c.eval z s) (r.eval z s)) := by
  have h := mask_ok hk w t r ha (unary_ok hk c r o hx hy)
  cases o <;> exact h

theorem binary_row (hk : K.eval z s = k) (w t c r : Expr v) (o : Lift.Mixed.Binary (k+1))
    {p q : Nat} (ha : a.eval z s = min p (r.eval z s+1)) (hb : b.eval z s = min q (r.eval z s+1))
    (hx : x.eval z s = (binaryLabel o).left) (hy : y.eval z s = (binaryLabel o).right) :
    Reads z s (row K w t c r a b x y (binaryLabel o).tag)
      (binTerm o (w.eval z s) (t.eval z s) p q (c.eval z s) (r.eval z s)) := by
  have h : 7 ≤ (binaryLabel o).tag := by
    cases o with
    | seed a => rcases a with (_|_) | (_|_|_) <;> simp [binaryLabel]
    | addLc f => cases f <;> simp [binaryLabel]
    | _ => simp [binaryLabel]
  rw [row, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact binary_term hk w t c r o ha hb hx hy

def dispatch (f : Nat → Sym v) (tag : Expr v) : Nat → Sym v
  | 0 => atom 0
  | n+1 => branch tag (.lit n) (dispatch f tag n) (f n)

theorem dispatch_ok {n : Nat} {f : Nat → Sym v} {tag : Expr v} {u : Term (k+1)}
    (ht : tag.eval z s < n) (h : Reads z s (f (tag.eval z s)) u) :
    Reads z s (dispatch f tag n) u := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [dispatch]
    refine by_lt (fun he => ih he) ?_
    intro he
    change ¬ tag.eval z s < n at he
    rw [← (show tag.eval z s = n by omega)]
    exact h

#print axioms mask_ok
#print axioms binary_row
#print axioms dispatch_ok
end CCV.MixedDigits.Path
