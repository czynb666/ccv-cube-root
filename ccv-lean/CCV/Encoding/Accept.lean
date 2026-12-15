import CCV.Encoding.Rows
import CCV.Encoding.Codec

namespace CCV.Encoding

open Model Words

def cmpBit (w i : Nat) : Expr := eqBits (i * stride w) 3 6

def limitTest (w n m s : Nat) : Expr :=
  Counter.fits (height w n m) n s (cmpBit w)

def accept (w n m s : Nat) : Expr := .and (checkRows w n m) (limitTest w n m s)

/-- For a family indexed by the number of input bits, length is a static check. -/
def acceptBits (w n m s len : Nat) : Expr :=
  if len = n * stride w then accept w n m s else .lit false

def rejectBits (w n m s len : Nat) : Expr := .not (acceptBits w n m s len)

variable {w n m i s : Nat} {ρ : Nat → Bool} {gs : List BGate} {g : BGate}

theorem eval_cmpBit (hd : decodeNet w n ρ = some gs) (he : gs[i]? = some g) :
    (cmpBit w i).eval ρ = g.isCmp := by
  have h := Row.decode_eq_some_iff.mp (((decodeNet_iff.mp hd).2 i (row_lt hd he)).trans he)
  apply Bool.eq_iff_iff.mpr
  rw [cmpBit, eval_eqBits]
  change (readRow w i ρ).tag = 6 ↔ _
  rw [h]
  cases g <;> simp [encodeRow, BGate.isCmp]

theorem eval_limitTest (hd : decodeNet w n ρ = some gs) (m s : Nat) :
    (limitTest w n m s).eval ρ = true ↔ gs.countP BGate.isCmp ≤ s := by
  have hh := height_spec w n m
  have hc := Counter.ones_countP (f := cmpBit w) (ρ := ρ) (gs := gs)
    (fun _ _ e => eval_cmpBit hd e)
  rw [(decodeNet_iff.mp hd).1] at hc
  rw [limitTest, Counter.eval_fits ρ (by omega), hc]

theorem eval_accept (w n m s : Nat) (ρ x : Nat → Bool) :
    (accept w n m s).eval ρ = true ↔
    ∃ gs, decodeNet w n ρ = some gs ∧ Inputs m gs ∧
      gs.countP BGate.isCmp ≤ s ∧ ∃ t, bRun x gs = some t := by
  rw [accept, Expr.eval, Bool.and_eq_true, eval_checkRows]
  constructor
  · rintro ⟨⟨gs, hd, ha, hl⟩, hs⟩
    exact ⟨gs, hd, ha, (eval_limitTest hd m s).mp hs, (bRun_iff_legal x gs).mpr hl⟩
  · rintro ⟨gs, hd, ha, hs, hr⟩
    exact ⟨⟨gs, hd, ha, (bRun_iff_legal x gs).mp hr⟩, (eval_limitTest hd m s).mpr hs⟩

theorem eval_acceptBits (w n m s : Nat) (bs : List Bool) (x : Nat → Bool) :
    (acceptBits w n m s bs.length).eval (codeInput bs) = true ↔
    ∃ gs, decodeBits w n bs = some gs ∧ Inputs m gs ∧
      gs.countP BGate.isCmp ≤ s ∧ ∃ t, bRun x gs = some t := by
  unfold acceptBits decodeBits
  split
  · exact eval_accept _ _ _ _ _ x
  · simp [Expr.eval]

theorem eval_rejectBits (w n m s : Nat) (bs : List Bool) (x : Nat → Bool) :
    (rejectBits w n m s bs.length).eval (codeInput bs) = true ↔
    (bs.length ≠ n * stride w ∨ ∃ i, i < n ∧ (readRow w i (codeInput bs)).Malformed) ∨
    ∃ gs, decodeBits w n bs = some gs ∧
      (¬ Inputs m gs ∨ s < gs.countP BGate.isCmp ∨ bRun x gs = none) := by
  rw [rejectBits, Expr.eval, Bool.not_eq_true', ← Bool.not_eq_true,
    eval_acceptBits w n m s bs x, ← decodeBits_eq_none_iff]
  cases hd : decodeBits w n bs with
  | none => simp
  | some gs =>
    cases hr : bRun x gs <;> by_cases ha : Inputs m gs <;> simp [ha, hr, Nat.not_le]

theorem eval_acceptBits_of_encode {bs : List Bool} (h : encodeBits w gs = some bs)
    (m s : Nat) (x : Nat → Bool) :
    (acceptBits w gs.length m s bs.length).eval (codeInput bs) = true ↔
      Inputs m gs ∧ gs.countP BGate.isCmp ≤ s ∧ ∃ t, bRun x gs = some t := by
  rw [eval_acceptBits w gs.length m s bs x, decodeBits_encodeBits h]
  simp

theorem encode_accepted {x : Nat → Bool} {t : Store Bool} (run : bRun x gs = some t)
    (ha : Inputs m gs) (hs : gs.countP BGate.isCmp ≤ s) (hw : payloadWidth gs.length m ≤ w) :
    ∃ bs, encodeBits w gs = some bs ∧
      (acceptBits w gs.length m s bs.length).eval (codeInput bs) = true := by
  have hl := (bRun_iff_legal x gs).mp ⟨t, run⟩
  have fit := Fits.of_topological (Nat.le_refl gs.length) hw ha (fun e hp => hl.ref_lt e hp)
  cases he : encodeBits w gs with
  | none => exact False.elim (encodeBits_eq_none_iff.mp he fit)
  | some bs => exact ⟨bs, rfl, (eval_acceptBits_of_encode he m s x).mpr ⟨ha, hs, t, run⟩⟩

#print axioms eval_limitTest
#print axioms eval_accept
#print axioms eval_acceptBits
#print axioms eval_rejectBits
#print axioms eval_acceptBits_of_encode
#print axioms encode_accepted

end CCV.Encoding
