import CCV.RowLayout.Input
import CCV.SeriesDag.Layout
import CCV.Encoding.ExtraBits

namespace CCV.RowLayout
open Words Sharing SeriesDag Encoding.Extra

/-- The first two bits distinguish sources, inverse and binary mean.
    Both unused address fields have canonical zero bits. -/
def recordBit (k j : Nat) (r : Series.Row) : Bool :=
  if j = 0 then match r with
    | .inv _ | .avg _ _ => true
    | _ => false
  else if j = 1 then match r with
    | .minus | .avg _ _ => true
    | _ => false
  else if j < 2+k then match r with
    | .inv a | .avg a _ => digit a (j-2)
    | _ => false
  else match r with
    | .avg _ b => digit b (j-(2+k))
    | _ => false

def maskBit (M j : Nat) (r : Series.Row) : Bool :=
  if j = 0 then isPlus r else if j = 1 then isMinus r else
  if j < 2+M then isInv r (j-2) else
  if j < 2+M+M then isLhs r (j-(2+M)) else isRhs r (j-(2+M+M))

def pitch (n : Nat) := stride (11*n) + Layout.signals (11*n)

def rowQuery (M j : Nat) (r : Series.Row) :=
  if j < stride M then recordBit (Series.rounds M) j r else maskBit M (j - stride M) r

def optionBit (j : Nat) : Option Nat → Bool
  | none => false
  | some r => if j = 0 then true else digit r (j-1)

def portExpr (n : Nat) (t : Table) (p j : Nat) : Expr :=
  Encoding.anyTree (11*n) fun r => .and (t p r) (.lit (optionBit j (some r)))

def readPort (k : Nat) (v : Env) : Option Nat :=
  if v 0 then some (readField v k 1) else none

variable {n w m p M i k : Nat} {ρ x : Env} {gs : List Model.BGate} {t : Table}

theorem portExpr_eval (a : Raw w n m ρ x gs)
    (ht : Ports n ρ t (Lift.Scalar.net x gs).ports.out) (hp : p < 2*n) (j : Nat) :
    (portExpr n t p j).eval ρ = optionBit j ((Lift.Scalar.net x gs).ports.out p) := by
  apply Bool.eq_iff_iff.mpr
  rw [portExpr, Encoding.eval_anyTree]
  simp only [Expr.eval, Bool.and_eq_true]
  constructor
  · rintro ⟨r, hr, he, hbit⟩
    rw [(ht p hp r hr).mp he]
    exact hbit
  · intro hbit
    cases e : (Lift.Scalar.net x gs).ports.out p with
    | none => rw [e] at hbit; cases hbit
    | some r =>
      rw [e] at hbit
      exact ⟨r, a.out_lt e, (ht _ hp _ (a.out_lt e)).mpr e, hbit⟩

theorem portExpr_depth (ht : ∀ p r, (t p r).depth ≤ 0) (w n m p j : Nat) :
    (portExpr n t p j).depth ≤ wide w n m := by
  have hn : 11*n ≤ 2^(Encoding.height w n m + 3) := by
    have := Encoding.height_spec w n m
    rw [Nat.pow_add, show (2:Nat)^3 = 8 by decide]
    omega
  refine Nat.le_trans (Encoding.depth_anyTree_of_le (d := 1) hn ?_) (by unfold wide; omega)
  intro r _
  have := ht p r
  simp only [Expr.depth]
  omega

theorem field_of_digits {a b : Nat} (ha : a < 2^k)
    (hv : ∀ j, j < k → ρ (b+j) = digit a j) : readField ρ k b = a := by
  refine Eq.trans (val_congr (ρ := ρ) (σ := ρ) (y := binary a) ?_) (val_binary _ ha)
  exact hv

theorem readPort_eq {o : Option Nat} (hb : ∀ r, o = some r → r < 2^k)
    (hv : ∀ j, j < 1+k → ρ j = optionBit j o) : readPort k ρ = o := by
  rw [readPort, hv 0 (by omega)]
  cases o with
  | none => rfl
  | some r =>
    change some (readField ρ k 1) = some r
    apply congrArg some
    apply field_of_digits (hb r rfl)
    intro j hj
    rw [hv _ (by omega), optionBit, ite_eq_right (by omega), show 1+j-1=j by omega]

theorem readRow_eq {r : Series.Row} (hb : Series.Row.earlier i r) (hi : i < M)
    (hv : ∀ j, j < stride M → ρ j = recordBit (Series.rounds M) j r) :
    readRow (Series.rounds M) ρ = r := by
  have h := Nat.lt_of_lt_of_le hi (Series.rounds_cover M)
  unfold stride at hv
  rw [readRow, hv 0 (by omega), hv 1 (by omega)]
  cases r with
  | plus | minus => rfl
  | inv a =>
    change Series.Row.inv (readField ρ (Series.rounds M) 2) = Series.Row.inv a
    apply congrArg Series.Row.inv
    apply field_of_digits (Nat.lt_trans hb h)
    intro j hj
    rw [hv _ (by omega), recordBit, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel_left]
  | avg a b =>
    change Series.Row.avg (readField ρ (Series.rounds M) 2)
      (readField ρ (Series.rounds M) (2+Series.rounds M)) = Series.Row.avg a b
    change a < i ∧ b < i at hb
    congr 1
    · apply field_of_digits (Nat.lt_trans hb.1 h)
      intro j hj
      rw [hv _ (by omega), recordBit, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · apply field_of_digits (Nat.lt_trans hb.2 h)
      intro j hj
      rw [hv _ (by omega), recordBit, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), Nat.add_sub_cancel_left]

#print axioms portExpr_eval
#print axioms readPort_eq
#print axioms readRow_eq

end CCV.RowLayout
