import CCV.MixedDigits.PathMatrix
import CCV.MixedDigits.UnaryControl
import CCV.MixedDigits.Rows

namespace CCV.MixedDigits.Path
open IndexExpr
open Lift.Mixed (Linear Binary)
open MixedStatic (Field)

variable {k v z : Nat} {s : Registers.Bank v} {K x y : Expr v}

/-- Finite operator tag and at most two zero-based atom indices. -/
structure Label where
  tag : Nat
  left : Nat := 0
  right : Nat := 0

def unaryLabel (r : Nat) : Linear (k+1) → Label
  | .dual => { tag := 3 }
  | .perm f => ⟨4, (f ((Field.A r).probe k)).val, (f (Fin.last k)).val⟩
  | .ellP i => ⟨5,i.val,0⟩
  | .scaledQ i => ⟨6,i.val,0⟩

def binaryLabel : Binary (k+1) → Label
  | .seed (.bit false) | .seed (.plane .bot) => { tag := 7 }
  | .seed (.bit true) | .seed (.plane .top) => { tag := 8 }
  | .seed (.plane (.atom i)) => ⟨9,i.val,0⟩
  | .add => { tag := 10 }
  | .pack i j => ⟨11,i.val,j.val⟩
  | .addLc .neg | .addLc (.splitP _) => { tag := 12 }
  | .addLc .meet => { tag := 13 }
  | .addLc .join => { tag := 14 }
  | .addLc .dual => { tag := 15 }
  | .addLc (.splitQ _) => { tag := 16 }
  | .addLc (.pack i j) => ⟨17,i.val,j.val⟩

def Label.Fits (k : Nat) (u : Label) : Prop := u.tag < 18 ∧ u.left < k+1 ∧ u.right < k+1

theorem unary_fits (r : Nat) (o : Linear (k+1)) : (unaryLabel r o).Fits k := by
  cases o <;> simp [unaryLabel,Label.Fits]

theorem binary_fits (o : Binary (k+1)) : (binaryLabel o).Fits k := by
  cases o with
  | seed v => rcases v with (_|_) | (_|_|_) <;> simp [binaryLabel, Label.Fits]
  | addLc f => cases f <;> simp [binaryLabel, Label.Fits]
  | _ => simp [binaryLabel, Label.Fits]

def tagTerm (t : Expr v) := same t 1 (atom 1) (same t 2 (neg (atom 1)) (atom 0))

private theorem tag_ok (t : Expr v) : Reads z s (tagTerm t) (UnaryRow.tagTerm (n := k+1) (t.eval z s)) := by
  unfold UnaryRow.tagTerm
  refine by_eq ?_ ?_
  · intro h; rw [ite_eq_left (show t.eval z s = 1 from h)]; exact one
  intro h; rw [ite_eq_right (show t.eval z s ≠ 1 from h)]
  refine by_eq ?_ ?_
  · intro h; rw [ite_eq_left (show t.eval z s = 2 from h)]; exact Reads.neg one
  · intro h; rw [ite_eq_right (show t.eval z s ≠ 2 from h)]; exact zero

def unary (tag : Nat) (K c r x y : Expr v) : Sym v :=
  let H := Matrix.basis K r
  match tag with
  | 3 => (Matrix.scl Matrix.sigma H.hat).coord K c
  | 4 => tagTerm (UnaryRow.tagE K r c x y)
  | 5 => (Matrix.scalar (add H.a (dot (Matrix.normal x) H.vec))).coord K c
  | _ => (Matrix.scl (inv Matrix.sigma)
      (Matrix.scalar (sub H.a (dot (Matrix.normal x) H.vec)))).coord K c

theorem unary_ok (hk : K.eval z s = k) (c r : Expr v) (o : Linear (k+1))
    (hx : x.eval z s = (unaryLabel (r.eval z s) o).left)
    (hy : y.eval z s = (unaryLabel (r.eval z s) o).right) :
    Reads z s (unary (unaryLabel (r.eval z s) o).tag K c r x y)
      (UnaryRow.cell o (c.eval z s) (r.eval z s)) := by
  have H := basis_ok hk r
  cases o with
  | dual => exact (H.hat.scl sigma_ok).coord hk
  | perm f =>
    have hh := tag_ok (k := k) (s := s) (z := z) (UnaryRow.tagE K r c x y)
    rw [UnaryRow.eval_tagE, hk, hx, hy] at hh
    exact hh
  | ellP i => exact (Matches.scalar (H.a.add ((normal_ok (i := i) hx).dot H.vec))).coord hk
  | scaledQ i =>
    exact ((Matches.scalar (H.a.sub ((normal_ok (i := i) hx).dot H.vec))).scl
      (Reads.inv sigma_ok)).coord hk

namespace Matrix
def seed (U V P : Matrix v) := (scl U.a P).plus (scl V.a ((scalar (atom 1)).minus P))
def correct (U V X : Matrix v) := U.plus (scl V.a X.lc)
def binary (x y : Expr v) (U V : Matrix v) : Nat → Matrix v
  | 7 => seed U V (scalar (atom 0))
  | 8 => seed U V (scalar (atom 1))
  | 9 => seed U V (projector x)
  | 10 => U.plus V
  | 11 => (scl U.a (projector x)).plus (scl V.a (projector y))
  | 12 => correct U V (scalar (atom 1))
  | 13 => correct U V (scalar (inv two))
  | 14 => correct U V (scalar two)
  | 15 => correct U V (scalar sigma)
  | 16 => correct U V (scalar (inv sigma))
  | _ => correct U V ((projector x).plus (projector y))
end Matrix

variable {U V X : Matrix v} {A B Y : BMat (k+1)}

theorem Matches.seed (hu : Matches z s U A) (hv : Matches z s V B) (hx : Matches z s X Y) :
    Matches z s (Matrix.seed U V X)
      (.add (.scl A.a Y) (.scl B.a (.sub (.scalar .one) Y))) :=
  (hx.scl hu.a).add (((Matches.scalar one).sub hx).scl hv.a)

theorem Matches.correct (hu : Matches z s U A) (hv : Matches z s V B) (hx : Matches z s X Y) :
    Matches z s (Matrix.correct U V X)
      (.add A (.scl B.a (.sub (.scalar .one) (.inv (.add Y (.scalar .one)))))) :=
  hu.add (hx.lc.scl hv.a)

theorem binary_ok (hu : Matches z s U A) (hv : Matches z s V B) (o : Binary (k+1))
    (hx : x.eval z s = (binaryLabel o).left) (hy : y.eval z s = (binaryLabel o).right) :
    Matches z s (Matrix.binary x y U V (binaryLabel o).tag) (BMat.bin o A B) := by
  cases o with
  | add => exact hu.add hv
  | pack i j => exact ((projector_ok (i := i) hx).scl hu.a).add ((projector_ok (i := j) hy).scl hv.a)
  | seed a =>
    rcases a with (_|_) | (_|i|_)
    · exact hu.seed hv (Matches.scalar zero)
    · exact hu.seed hv (Matches.scalar one)
    · exact hu.seed hv (Matches.scalar zero)
    · exact hu.seed hv (projector_ok (i := i) hx)
    · exact hu.seed hv (Matches.scalar one)
  | addLc f =>
    cases f with
    | neg | splitP => exact hu.correct hv (Matches.scalar one)
    | meet => exact hu.correct hv (Matches.scalar (Reads.inv two_ok))
    | join => exact hu.correct hv (Matches.scalar two_ok)
    | dual => exact hu.correct hv (Matches.scalar sigma_ok)
    | splitQ => exact hu.correct hv (Matches.scalar (Reads.inv sigma_ok))
    | pack i j => exact hu.correct hv ((projector_ok (i := i) hx).add (projector_ok (i := j) hy))

#print axioms unary_ok
#print axioms binary_ok
end CCV.MixedDigits.Path
