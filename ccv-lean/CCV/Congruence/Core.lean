import CCV.Spin.Laws
import CCV.Spin.Bounds

namespace CCV.Congruence

open CCV.Ball CCV.Spin CCV.Model CCV.Lift CCV.Lift.Mixed

variable {n : Nat} {V : Type} [Space V]

/-- A finite positive expression in one parent. The same expression acts on
    all input matrices, including coefficients outside the positive cone. -/
inductive Kraus (R : Rep n V) : (Mat n → Mat n) → Prop where
  | ident : Kraus R (fun X => X)
  | direct {F : Mat n → Mat n} (c : Ball.Congruence V V)
      (h : ∀ X u v, ip v (R.op (F X) u) = ip (c.map v) (R.op X (c.map u))) : Kraus R F
  | sandwich (S : Mat n) : Kraus R (compress S)
  | scale {F : Mat n → Mat n} {t : Rat} (h : Kraus R F) (ht : 0 ≤ t) :
      Kraus R (fun X => scl t (F X))
  | plus {F G : Mat n → Mat n} (h : Kraus R F) (k : Kraus R G) :
      Kraus R (fun X => add (F X) (G X))
  | comp {F G : Mat n → Mat n} (h : Kraus R F) (k : Kraus R G) :
      Kraus R (fun X => F (G X))

theorem kraus_hat (hn : 2 ≤ n) : Kraus (concrete hn) hat := by
  apply Kraus.direct (Tensor.hatCongruence n)
  intro X u v
  rw [Tensor.op_hat, Tensor.sign_sa]
  rfl

def BiKraus (R : Rep n V) (H : Mat n → Mat n → Mat n) : Prop :=
  ∃ F G, Kraus R F ∧ Kraus R G ∧ ∀ X Y, H X Y = add (F X) (G Y)

def UnOK : Unary n → Prop
  | .lin (.perm f) => AtomPermutation f
  | _ => True

def BinOK : Binary n → Prop
  | .pack i j => i ≠ j
  | _ => True

def RowOK : Row (lang n) → Prop
  | .src _ => True
  | .un a _ => UnOK a
  | .bin a _ _ => BinOK a

variable (R : Rep n V)

def UnitBound (A : Mat n) : Prop := Lower (1/4) (R.op A) ∧ Upper 3 (R.op A)

abbrev unitAlg := alg (ops R) (scalar 1)

/-- Local derivation at scale one, with identities at the external inputs. -/
inductive UnitExpr : Expr (lang n) → Mat n → Prop where
  | port (p : Nat) : UnitExpr (.port p) (scalar 1)
  | src (a : Source) (h : UnitBound R ((unitAlg R).src a)) :
      UnitExpr (.src a) ((unitAlg R).src a)
  | un (a : Unary n) {e : Expr (lang n)} {A : Mat n} (p : UnitExpr e A)
      (ok : UnOK a) (h : UnitBound R ((unitAlg R).un a A)) :
      UnitExpr (.un a e) ((unitAlg R).un a A)
  | bin (a : Binary n) {e f : Expr (lang n)} {A B : Mat n}
      (p : UnitExpr e A) (q : UnitExpr f B) (ok : BinOK a)
      (h : UnitBound R ((unitAlg R).bin a A B)) : UnitExpr (.bin a e f) ((unitAlg R).bin a A B)

def UnitOutput : Option (Expr (lang n)) → Prop
  | none => True
  | some e => UnitExpr R e (scalar 1)

def LocalUnit : Prop := ∀ (x : Nat → Bool) (g : Gate n) (w : Nat → Option (Val n)) z,
  g.eval x w = some z → UnitOutput R (emit x g).1 ∧ UnitOutput R (emit x g).2

def UnitRows (rs : List (Row (lang n))) : Prop :=
  ∀ i row, rs[i]? = some row → RowOK row ∧
    ∃ A, read (unitAlg R) rs i = some A ∧ UnitBound R A

end CCV.Congruence
