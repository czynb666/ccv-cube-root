import CCV.MixedDigits.UnaryKey

namespace CCV.MixedDigits.UnaryRow
open IndexExpr MixedStatic
open Dictionary (radix count pop recover)
open MixedBridge (precision)
open MixedInput (inputs)
open MixedSchedule (variables)
open Control (eqE eval_eqE Short Emits)

variable {v : Nat}

def radixE (m P k : Expr v) : Expr v :=
  17 + (15 + m + 2*P + (k+1)).top * 2 + (17*P+1).top * 2

theorem eval_radixE (m P k : Expr v) (L : Nat) (s : Registers.Bank v) :
    (radixE m P k).eval L s = radix (m.eval L s) (P.eval L s) (k.eval L s + 1) := by
  simp only [radix, MixedInput.numBits, Encoding.Extra.Mixed.size, Encoding.Extra.width,
    Nat.pow_succ]
  rfl

def popE (R w : Expr v) : Nat → Expr v
  | 0 => w % R
  | i+1 => popE R (w/R) i

theorem eval_popE (R w : Expr v) (i L : Nat) (s : Registers.Bank v) :
    (popE R w i).eval L s = pop (R.eval L s) (w.eval L s) i := by
  induction i generalizing w with
  | zero => rfl
  | succ i ih => rw [popE, ih, pop]; rfl

/-- Fields 0, 1, 6, 7 and 10 are the local slot, opcode, two images and first parent. -/
def keyE (m P k p r w : Expr v) : Expr v :=
  let g := popE (radixE m P k) w
  eqE (g 1) 12 (selectE P k p r (g 10 - 1) (g 6) (g 7) (g 0)) 0

theorem eval_keyE (m P k p r w : Expr v) (L : Nat) (s : Registers.Bank v) :
    (keyE m P k p r w).eval L s =
      let R := radix (m.eval L s) (P.eval L s) (k.eval L s + 1)
      if pop R (w.eval L s) 1 = 12 then
        keyTag (P.eval L s) (k.eval L s) (p.eval L s) (r.eval L s) R (w.eval L s) else 0 := by
  have e (a : Expr v) : (a-1).eval L s = a.eval L s - 1 := rfl
  simp only [keyE, eval_eqE, eval_selectE, e, eval_popE, eval_radixE]
  rfl

/-- Off-branch requests denote the empty row. The guard is executed by `keyE`. -/
def permOnly (m P k r w : Nat) : Option (Slots.Mix.Node (k+1)) :=
  let R := radix m P (k+1)
  if pop R w 1 = 12 then recover ((Field.A r).probe k) (Fin.last k) R w else none

def args (m P k p r w : Nat) (den : Bool) (l : Nat) : Registers.Bank 8 :=
  push m (push P (push k (push p (push r (push w (push den.toNat (push l Control.empty)))))))

/-- On a live bit position the sign extension of -1 is always set, so the word
    width and the stage need not be arguments to the machine. -/
def program : Expr 8 :=
  let tag := keyE (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
  tagBit tag (.var 6) (.var 7)

theorem eval_program (L m P k j p r w : Nat) (den : Bool) (l : Nat) (hl : l < precision P k+2) :
    program.eval L (args m P k p r w den l) =
      (query P k j p (.A r) den l (permOnly m P k r w)).toNat := by
  have he : (Expr.var 7).eval L (args m P k p r w den l) < precision P k+2 := by
    change l < precision P k+2
    exact hl
  rw [program, eval_tagBit (k+1) j (precision P k) _ (.var 6) (.var 7) L
    (args m P k p r w den l) (den := den) rfl he, eval_keyE]
  let R := radix m P (k+1)
  change (digit (precision P k) ((tagTerm (n := k+1)
    (if pop R w 1 = 12 then keyTag P k p r R w else 0)).eval j) den l).toNat = _
  unfold permOnly
  dsimp only [R]
  split
  next ht => exact congrArg Bool.toNat (keyTag_recover _ _ _ _ _ _ _ _ _ ht)
  · rfl

theorem perm_exec {L d m P k p r w l : Nat} {den : Bool} (j : Nat)
    (hs : Short d L (args m P k p r w den l)) (hl : l < precision P k+2) :
    Emits d program L (args m P k p r w den l)
      (query P k j p (.A r) den l (permOnly m P k r w)) :=
  Control.emits _ hs (eval_program L m P k j p r w den l hl)

private theorem count_short : ∃ c, ∀ m P k, 0 < P →
    count m P (k+1) < (inputs m P (k+1)+2)^c := by
  let e : Expr 3 := (radixE (.var 0) (.var 1) (.var 2)).powC 12
  refine ⟨e.degree 1, ?_⟩
  intro m P k hP
  let L := inputs m P (k+1)
  let s := push m (push P (push k Control.empty))
  have hs : m + P + (k+1) ≤ L := (MixedSchedule.Bounds.nonempty m (k+1) hP).1
  have h : Short 1 L s := by
    unfold s
    repeat' first | exact Control.short_empty _ _ | apply Short.push _ (by rw [Nat.pow_one]; omega)
  have he : e.eval L s = count m P (k+1) := by
    unfold e
    rw [Expr.eval_powC, eval_radixE]
    rfl
  rw [← he]
  exact (e.small_of_bound 1 L s h (Nat.le_refl _)).lt

theorem args_short : ∃ d, ∀ m P k p r w den l, 0 < P → p < variables P (k+1) →
    r < variables P (k+1) → w < count m P (k+1) → l < precision P k+2 →
    Short d (inputs m P (k+1)) (args m P k p r w den l) := by
  obtain ⟨b,hb⟩ := count_short
  obtain ⟨c,hc⟩ := MixedBridge.shape_bound
  let d := max 24 (max b c)
  refine ⟨d, ?_⟩
  intro m P k p r w den l hP hp hr hw hl
  let L := inputs m P (k+1)
  obtain ⟨hs, _, ht⟩ := MixedSchedule.Bounds.nonempty m (k+1) hP
  have hs' : m + P + (k+1) ≤ L := hs
  have hv : variables P (k+1) + 2 ≤ (L+2)^d :=
    Nat.le_trans ht.vars.poly (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
  have hw' : count m P (k+1) < (L+2)^d := Nat.lt_of_lt_of_le (hb m P k hP)
    (Nat.pow_le_pow_right (by omega) (by unfold d; omega))
  have hl' : MixedBridge.shape P k ≤ (L+2)^d := Nat.le_trans (hc P k L (by omega) (by omega))
    (Nat.pow_le_pow_right (by omega) (by unfold d; omega))
  unfold MixedBridge.shape at hl'
  have base : L+2 ≤ (L+2)^d := Nat.le_self_pow (by unfold d; omega) _
  have := Bool.toNat_le den
  unfold args
  change Short d L _
  repeat' first | exact Control.short_empty _ _ | apply Short.push _ (by omega)

/-- The same short program emits the literal for every permutation job in the
    padded dictionary. No validity or consistency of the key fields is required. -/
theorem perm_uniform : ∃ d, ∀ m P k j p r w den l, 0 < P → p < variables P (k+1) →
    r < variables P (k+1) → w < count m P (k+1) → l < precision P k+2 →
    pop (radix m P (k+1)) w 1 = 12 →
    Emits d program (inputs m P (k+1)) (args m P k p r w den l)
      (query P k j p (.A r) den l
        (recover ((Field.A r).probe k) (Fin.last k) (radix m P (k+1)) w)) := by
  obtain ⟨d,h⟩ := args_short
  refine ⟨d, ?_⟩
  intro m P k j p r w den l hP hp hr hw hl ht
  have he := perm_exec j (h m P k p r w den l hP hp hr hw hl) hl
  simpa only [permOnly, ite_eq_left ht] using he

#print axioms eval_program
#print axioms perm_exec
#print axioms args_short
#print axioms perm_uniform

end CCV.MixedDigits.UnaryRow
