import CCV.MixedProbe.Base

namespace CCV.MixedProbe

open Words Sharing MixedInput Encoding.Extra.Mixed

variable {m n N d : Nat} {b : Data m n N} {ρ : Env}

private def readBit (a : Nat) (f : Bool → Expr) : Expr :=
  .or (.and (.var a) (f true)) (.and (.not (.var a)) (f false))

private theorem readBit_eval (a : Nat) (f : Bool → Expr) :
    (readBit a f).eval ρ = (f (ρ a)).eval ρ := by
  cases h : ρ a <;> simp [readBit, Expr.eval, h]

private theorem readBit_depth {f : Bool → Expr} (a : Nat) (hf : ∀ c, (f c).depth ≤ d) :
    (readBit a f).depth ≤ d + 3 := by
  have := hf true
  have := hf false
  simp only [readBit, Expr.depth]
  omega

/-- Read the low bits first, extending the selected value as in `Words.val`. -/
private def readWord (a : Nat → Nat) : Nat → (Nat → Expr) → Expr
  | 0, f => f 0
  | w+1, f => readWord a w fun lo => readBit (a w) fun c => f (lo + 2^w * c.toNat)

private theorem readWord_eval {a : Nat → Nat} {w : Nat} {σ : Env} {x : Word}
    (h : ∀ j, j < w → ρ (a j) = (x j).eval σ) (f : Nat → Expr) :
    (readWord a w f).eval ρ = (f (val σ w x)).eval ρ := by
  induction w generalizing f with
  | zero => rfl
  | succ w ih =>
    rw [readWord, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), readBit_eval,
      h w (Nat.lt_succ_self _), val]

private theorem readWord_depth {f : Nat → Expr} (a : Nat → Nat) (w : Nat)
    (hf : ∀ z, (f z).depth ≤ d) : (readWord a w f).depth ≤ d + 3*w := by
  induction w generalizing f d with
  | zero => exact hf 0
  | succ w ih =>
    rw [readWord, show d + 3*(w+1) = d + 3 + 3*w by omega]
    apply ih
    intro lo
    exact readBit_depth _ (fun _ => hf _)

private def readOp (m n N i u : Nat) (f : Option Nat → Expr) : Expr :=
  let a := addr m n N (lane n (2*i+u))
  readBit (a 1) fun present =>
    if present then readWord (fun j => a (j+4)) (numBits n) (fun z => f (some z))
    else f none

private theorem readOp_eval (h : Connected b ρ) (i : Fin n) {u : Nat} (hu : u < 2)
    (f : Option Nat → Expr) :
    (readOp m n N i u f).eval ρ = (f (operand n (output b) i u)).eval ρ := by
  have hr : lane n (2*i.val+u) < bands n := by unfold lane bands; omega
  simp only [readOp, readBit_eval, h.cell _ hr 1 (by unfold pitch; omega), operand]
  split
  · apply readWord_eval
    intro j hj
    exact h.cell _ hr _ (by have := bits_le n; unfold pitch; omega)
  · rfl

private theorem readOp_depth {f : Option Nat → Expr} (m n N i u : Nat)
    (hf : ∀ p, (f p).depth ≤ d) : (readOp m n N i u f).depth ≤ d + 3*numBits n + 3 := by
  simp only [readOp]
  apply readBit_depth
  intro present
  split
  · exact readWord_depth _ _ (fun _ => hf _)
  · exact Nat.le_trans (hf none) (Nat.le_add_right _ _)

def fields (m n N i : Nat) (f : Fields) : Expr :=
  readBit (addr m n N (lane n (2*i)) 2) fun c =>
  readWord (addr m n N (4*n+3+(3*n+1+i))) (numBits n) fun z =>
  readOp m n N i 0 fun p => readOp m n N i 1 (f c z p)

theorem fields_eval (h : Connected b ρ) (i : Fin n) (f : Fields) :
    (fields m n N i f).eval ρ =
      (f (loadAt n (output b) i) (startAt n (output b) i)
        (operand n (output b) i 0) (operand n (output b) i 1)).eval ρ := by
  let r := 4*n+3+(3*n+1+i.val)
  have hs (j : Nat) (hj : j < numBits n) :
      ρ (addr m n N r j) = (Expr.var j).eval (output b r) :=
    h.cell _ (by unfold r bands; omega) _ (by have := bits_le n; unfold pitch; omega)
  rw [fields, readBit_eval, h.cell _ (by unfold lane bands; omega) _ (by unfold pitch; omega),
    readWord_eval hs, readOp_eval h i (u := 0) (by decide), readOp_eval h i (u := 1) (by decide)]
  rfl

theorem fields_depth {f : Fields} (m n N i : Nat) (hf : ∀ c z p q, (f c z p q).depth ≤ d) :
    (fields m n N i f).depth ≤ d + (10 * numBits n + 16) := by
  let w := 3 * numBits n
  suffices h : (fields m n N i f).depth ≤ d + w + 3 + w + 3 + w + 3 from
    Nat.le_trans h (by unfold w; omega)
  unfold fields w
  apply readBit_depth
  intro c
  apply readWord_depth
  intro z
  apply readOp_depth
  intro p
  exact readOp_depth _ _ _ _ _ (hf c z p)

#print axioms fields_eval
#print axioms fields_depth

end CCV.MixedProbe
