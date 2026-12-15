import CCV.MixedStatic.Table
import CCV.MixedSchedule.BootBits

namespace CCV.MixedStatic
open MixedSeries MixedClear Sharing Words

variable {v : Trace} {ρ : Env} {z d B n p l : Nat} {R : System Fraction} {out : System Port}

def Field.InRange (n : Nat) : Field → Prop
  | .u => True
  | .A r => r < n
  | .Q r s => r < n ∧ s < n

def wire (a : Port) (den : Bool) (l : Nat) := if den then a.den l else a.num l

def address (out : System Port) (p : Nat) (F : Field) (den : Bool) (l : Nat) : Nat :=
  wire (F.read out p) den l

theorem field_entry (h : Inputs v ρ z d n B out R) (hp : p < n) {F : Field}
    (hf : F.InRange n) : Entry v ρ z d B (F.read out p) (F.read R p) := by
  cases F with
  | u => exact h.u p hp
  | A r => exact h.A p hp r hf
  | Q r s => exact h.Q p hp r hf.1 s hf.2

private theorem unsigned_bit (ρ : Env) (x : Word) (hl : l < n) :
    (x l).eval ρ = (BitVec.ofNat n (val ρ n x)).getLsbD l := by
  let f := fun i => (x i).eval ρ
  have he : val ρ n x = val f n (fun i => .var (0+i)) :=
    Encoding.Extra.val_congr fun i _ => by simp [f, Expr.eval]
  rw [he]
  exact (MixedSchedule.Boot.word_bit f hl).symm

theorem entry_bit {a : Port} {x : Fraction} (h : Entry v ρ z d B a x) (den : Bool)
    (hl : l < B+2) : Bit v ρ z d (wire a den l) (.lit (digit B x den l)) := by
  cases den with
  | false =>
    obtain ⟨w,hw,he⟩ := h.num
    have e := MixedSchedule.Boot.low_bit ρ w hl (Nat.le_refl _)
    rw [he] at e
    exact ⟨(hw l hl).lt, (hw l hl).eval.trans e, (hw l hl).depth⟩
  | true =>
    obtain ⟨w,hw,he⟩ := h.den
    have e := unsigned_bit ρ w hl
    rw [he] at e
    exact ⟨(hw l hl).lt, (hw l hl).eval.trans e, (hw l hl).depth⟩

theorem address_bit (h : Inputs v ρ z d n B out R) (hp : p < n) {F : Field}
    (hf : F.InRange n) (den : Bool) (hl : l < B+2) :
    Bit v ρ z d (address out p F den l) (.lit (digit B (F.read R p) den l)) :=
  entry_bit (field_entry h hp hf) den hl

#print axioms field_entry
#print axioms entry_bit
#print axioms address_bit

end CCV.MixedStatic
