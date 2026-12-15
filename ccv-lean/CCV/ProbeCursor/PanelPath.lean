import CCV.ProbeCursor.WordPath
import CCV.ProbeCursor.FieldsPanel

namespace CCV.ProbeCursor.PanelPath
open IndexExpr BuildCursor Short WordPath
open MixedDigits.Dictionary (encodeOp)

set_option autoImplicit false

def address (m P N r j : E) := PanelCursor.inputs m P N + (r * PanelCursor.pitch P + j)
def lane (P a : E) := 8*P + 5 + a

def number (m P N r w : E) (offset : Nat) (f : E → E → E) :=
  let b := 17*P+1
  word (b.log+1) (SeedCursor.Header.span b) w (fun j => address m P N r (j+.lit offset)) f

variable {z i raw : Nat} {m P N r u w : E}

private theorem number_ok {offset : Nat} {f : E → E → E} {F : Nat → Words.Expr}
    (hf : ∀ a p, Targets z i raw p (f a p) (F (val z i a))) :
    Targets z i raw w (number m P N r w offset f)
      (wordTree (fun j => MixedProbe.addr (val z i m) (val z i P) (val z i N) (val z i r) (j+offset))
        (MixedInput.numBits (val z i P)) F) := by
  unfold number
  exact word_ok (n := (17*P+1).log+1) (a := fun j => address m P N r (j+.lit offset))
    (SeedCursor.Header.eval_span (17*P+1) z (arg i)) (fun _ => rfl) hf

def operand (m P N r u w : E) (f : E → E → E) :=
  let row := lane P (2*r+u)
  bit w (address m P N row 1) fun c p =>
    .iteLt c 1 (f 0 p) (number m P N row p 4 (fun x q => f (x+1) q))

private theorem operand_ok {f : E → E → E} {F : Option Nat → Words.Expr}
    (hf : ∀ a p A, val z i a = encodeOp A → Targets z i raw p (f a p) (F A)) :
    Targets z i raw w (operand m P N r u w f)
      (opTree (val z i m) (val z i P) (val z i N) (val z i r) (val z i u) F) := by
  let row := lane P (2*r+u)
  let a := MixedProbe.addr (val z i m) (val z i P) (val z i N) (val z i row)
  unfold operand
  apply bit_ok (a := address m P N row 1) (F := fun present =>
    if present then wordTree (fun j => a (j+4)) (MixedInput.numBits (val z i P)) (fun y => F (some y))
    else F none)
  intro c p C hc
  unfold Targets
  rw [val, Expr.eval]
  change val z i c = _ at hc
  cases C with
  | false =>
    rw [ite_eq_left (show val z i c < val z i 1 by rw [hc]; exact Nat.zero_lt_one)]
    exact hf 0 p none rfl
  | true =>
    rw [ite_eq_right (show ¬val z i c < val z i 1 by rw [hc]; exact Nat.lt_irrefl 1)]
    exact number_ok (m := m) (P := P) (N := N) (r := row) (offset := 4)
      (f := fun y q => f (y+1) q) (F := fun y => F (some y))
      (fun y q => hf (y+1) q (some (val z i y)) rfl)

abbrev Body := E → E → E → E → E

def select (m P N r w : E) (f : Body) :=
  bit w (address m P N (lane P (2*r)) 2) fun c w =>
  number m P N (4*P+3+(3*P+1+r)) w 0 fun start w =>
  operand m P N r 0 w fun left w => operand m P N r 1 w fun right _ => f c start left right

theorem select_ok {f : Body} {F : MixedProbe.Fields}
    (hf : ∀ c start l u C L U, val z i c = Bool.toNat C → val z i l = encodeOp L →
      val z i u = encodeOp U → ∀ p, Targets z i raw p (f c start l u) (F C (val z i start) L U)) :
    Targets z i raw w (select m P N r w f)
      (MixedProbe.fields (val z i m) (val z i P) (val z i N) (val z i r) F) := by
  rw [panel_eq]
  unfold select
  apply bit_ok (a := address m P N (lane P (2*r)) 2)
  intro c p C hc
  apply number_ok (r := 4*P+3+(3*P+1+r)) (offset := 0)
  intro start q
  apply operand_ok
  intro l s L hl
  apply operand_ok
  intro u t U hu
  exact hf c start l u C L U hc hl hu t

#print axioms select_ok
end CCV.ProbeCursor.PanelPath
