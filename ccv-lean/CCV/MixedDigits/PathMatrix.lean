import CCV.MixedDigits.Path
import CCV.MixedDigits.Binary

namespace CCV.MixedDigits.Path
open IndexExpr
variable {v k z : Nat} {s : Registers.Bank v}

structure Matrix (v : Nat) where
  a : Sym v
  vec : Vec v

structure Matches (z : Nat) (s : Registers.Bank v) (A : Matrix v) (X : BMat (k+1)) : Prop where
  a : Reads z s A.a X.a
  vec : All z s A.vec X.z

namespace Matrix
def scalar (a : Sym v) : Matrix v := ⟨a, fun _ => atom 0⟩
def plus (x y : Matrix v) : Matrix v := ⟨add x.a y.a, fun i => add (x.vec i) (y.vec i)⟩
def minus (x y : Matrix v) : Matrix v := ⟨sub x.a y.a, fun i => sub (x.vec i) (y.vec i)⟩
def scl (a : Sym v) (x : Matrix v) : Matrix v := ⟨mul a x.a, fun i => mul a (x.vec i)⟩
def hat (x : Matrix v) : Matrix v := ⟨x.a, fun i => neg (x.vec i)⟩
def det (x : Matrix v) := sub (mul x.a x.a) (dot x.vec x.vec)
def inverse (x : Matrix v) := scl (inv x.det) x.hat
def lc (x : Matrix v) := minus (scalar (atom 1)) (inverse (plus x (scalar (atom 1))))
def coord (x : Matrix v) (K c : Expr v) : Sym v :=
  same c 0 x.a (branch c (K+1) (x.vec (c-1)) (atom 0))

def two : Sym v := add (atom 1) (atom 1)
def half : Sym v := div (atom 1) two
def sigma : Sym v := div (atom 2) (mul two (sub (atom 2) (atom 1)))
def normal (a : Expr v) : Vec v := fun i => sub (same i a (atom 1) (atom 0)) (div (atom 1) (atom 2))
def projector (a : Expr v) : Matrix v := ⟨half, fun i => mul half (normal a i)⟩
def basis (K r : Expr v) : Matrix v :=
  let t := r % (K+1)
  ⟨same t 0 (atom 1) (atom 0), fun i => same t 0 (atom 0)
    (same i K (neg (atom 1)) (same i (t-1) (atom 1) (atom 0)))⟩
end Matrix

namespace Matches
variable {X Y : BMat (k+1)} {A B : Matrix v} {x : Term (k+1)} {a : Sym v}

theorem scalar (h : Reads z s a x) : Matches z s (.scalar a) (.scalar x) := ⟨h, fun _ _ => zero⟩
theorem add (h : Matches z s A X) (g : Matches z s B Y) : Matches z s (.plus A B) (.add X Y) :=
  ⟨h.a.add g.a, fun i hi => (h.vec i hi).add (g.vec i hi)⟩
theorem sub (h : Matches z s A X) (g : Matches z s B Y) : Matches z s (.minus A B) (.sub X Y) :=
  ⟨h.a.sub g.a, fun i hi => (h.vec i hi).sub (g.vec i hi)⟩
theorem scl (h : Matches z s A X) (g : Reads z s a x) : Matches z s (.scl a A) (.scl x X) :=
  ⟨g.mul h.a, fun i hi => g.mul (h.vec i hi)⟩
theorem hat (h : Matches z s A X) : Matches z s A.hat X.hat :=
  ⟨h.a, fun i hi => (h.vec i hi).neg⟩
theorem det (h : Matches z s A X) : Reads z s A.det X.det :=
  (h.a.mul h.a).sub (h.vec.dot h.vec)
theorem inverse (h : Matches z s A X) : Matches z s A.inverse X.inv := h.hat.scl h.det.inv
theorem lc (h : Matches z s A X) : Matches z s A.lc
    (.sub (.scalar .one) (.inv (.add X (.scalar .one)))) :=
  (scalar one).sub (h.add (scalar one)).inverse

theorem coord {K c : Expr v} (h : Matches z s A X) (hk : K.eval z s = k) :
    Reads z s (A.coord K c) (X.coord (c.eval z s)) := by
  refine by_eq ?_ ?_
  · intro hc; rw [show c.eval z s = 0 from hc]; exact h.a
  intro hc
  have hc' : c.eval z s ≠ 0 := hc
  refine by_lt ?_ ?_
  · intro hu
    change c.eval z s < K.eval z s + 1 at hu
    have hi : (c-1).eval z s < k := by change c.eval z s - 1 < k; omega
    rw [show c.eval z s = (c-1).eval z s + 1 by change _ = c.eval z s - 1 + 1; omega,
      BMat.coord, dite_eq_left hi]
    exact h.vec _ (Nat.lt_succ_of_lt hi)
  · intro hu
    change ¬ c.eval z s < K.eval z s + 1 at hu
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hc'
    rw [hm, BMat.coord, dite_eq_right (by omega : ¬ m < k)]
    exact zero

end Matches

theorem two_ok : Reads z s Matrix.two (Term.two : Term (k+1)) := Reads.add one one
theorem half_ok : Reads z s Matrix.half (Term.half : Term (k+1)) := Reads.div one two_ok
theorem sigma_ok : Reads z s Matrix.sigma (Term.sigma : Term (k+1)) :=
  Reads.div dim (two_ok.mul (Reads.sub dim one))

theorem normal_ok {a : Expr v} {i : Fin (k+1)} (ha : a.eval z s = i.val) :
    All z s (Matrix.normal a) (Term.normal i) := by
  intro u hu
  unfold Term.normal
  refine Reads.sub (by_eq ?_ ?_) (Reads.div one dim)
  · intro he; rw [ite_eq_left (Fin.ext (he.trans ha))]; exact one
  · intro he; rw [ite_eq_right (show (⟨_,hu⟩ : Fin (k+1)) ≠ i from
      fun h => he ((congrArg Fin.val h).trans ha.symm))]; exact zero

theorem projector_ok {a : Expr v} {i : Fin (k+1)} (ha : a.eval z s = i.val) :
    Matches z s (Matrix.projector a) (BMat.projector i) :=
  ⟨half_ok, fun u hu => half_ok.mul (normal_ok ha u hu)⟩

theorem basis_ok {K : Expr v} (hk : K.eval z s = k) (r : Expr v) :
    Matches z s (Matrix.basis K r) (BMat.basis k (r.eval z s)) := by
  let t := r % (K+1)
  have ht : t.eval z s = r.eval z s % (k+1) := by rw [← hk]; rfl
  have he : t.eval z s = (0 : Expr v).eval z s ↔ r.eval z s % (k+1) = 0 := by rw [ht]; rfl
  constructor
  · simp only [BMat.basis, Matrix.basis]
    exact by_eq (fun h => by rw [ite_eq_left (he.mp h)]; exact one)
      (fun h => by rw [ite_eq_right (mt he.mpr h)]; exact zero)
  intro u hu
  have hl : u.eval z s = K.eval z s ↔ (⟨_,hu⟩ : Fin (k+1)) = Fin.last k := by
    rw [hk, Fin.ext_iff]; rfl
  have hp : u.eval z s = (t-1).eval z s ↔ (⟨_,hu⟩ : Fin (k+1)) =
      (MixedStatic.Field.A (r.eval z s)).probe k := by
    change u.eval z s = t.eval z s - 1 ↔ _
    rw [ht,Fin.ext_iff]; rfl
  simp only [BMat.basis, Matrix.basis]
  refine by_eq ?_ ?_
  · intro h; rw [ite_eq_left (he.mp h)]; exact zero
  intro h; rw [ite_eq_right (mt he.mpr h)]
  refine by_eq ?_ ?_
  · intro hl'; rw [ite_eq_left (hl.mp hl')]; exact Reads.neg one
  intro hl'; rw [ite_eq_right (mt hl.mpr hl')]
  exact by_eq (fun h => by rw [ite_eq_left (hp.mp h)]; exact one)
    (fun h => by rw [ite_eq_right (mt hp.mpr h)]; exact zero)

#print axioms Matches.inverse
#print axioms projector_ok
#print axioms basis_ok
end CCV.MixedDigits.Path
