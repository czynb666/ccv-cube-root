import CCV.MixedClear.Base

namespace CCV.MixedClear
open Sharing Series SeriesDag MixedSeries MixedBridge

def inputN (n b : Nat) := (n + n*n + n*n*n) * 2 * (b+2)

/-- Two adjacent little-endian words per fraction, numerator first. -/
def portAt (b l : Nat) : Port where
  num j := (l*2)*(b+2)+j
  den j := (l*2+1)*(b+2)+j

/-- Row-major blocks in the order `u, A, Q`; addresses depend only on the shape. -/
def pins (n b : Nat) : System Port where
  u i := portAt b i
  A i j := portAt b (n + (i*n+j))
  Q i j k := portAt b (n+n*n + ((i*n+j)*n+k))

private def fractionAt (n : Nat) (R : System Fraction) (l : Nat) : Fraction :=
  if l < n then R.u l else
  if l < n+n*n then R.A ((l-n)/n) ((l-n)%n) else
  let q := l-(n+n*n)
  R.Q (q/n/n) (q/n%n) (q%n)

private def fieldNat (b : Nat) (a : Fraction) (t : Nat) : Nat :=
  if t = 0 then (a.num % radix (b+2)).toNat else a.den

/-- The signed numerator is in two's complement. The unsigned denominator is
    taken directly from the supplied fraction, without reducing it. -/
def tape (n b : Nat) (R : System Fraction) : List Bool :=
  List.ofFn fun j : Fin (inputN n b) =>
    let w := j.val/(b+2)
    (fieldNat b (fractionAt n R (w/2)) (w%2)).testBit (j.val%(b+2))

theorem tape_length (n b : Nat) (R : System Fraction) :
    (tape n b R).length = inputN n b := List.length_ofFn

variable {n b l t : Nat} {v : Trace} {R : System Fraction} {F : System Rat} {a : Fraction}

private theorem tape_field (hr : Rep v (inputEnv (tape n b R)) (inputN n b) 0
    (inputN n b) id Words.Expr.var) (hl : l < n+n*n+n*n*n) (he : fractionAt n R l = a)
    (ht : t < 2) : Rep v (inputEnv (tape n b R)) (inputN n b) 0 (b+2)
      (fun j => (l*2+t)*(b+2)+j) (fun j => .lit ((fieldNat b a t).testBit j)) := by
  intro j hj
  have hlt := lane_bound (lane_bound hl ht) hj
  have h := hr _ hlt
  refine ⟨h.lt, h.eval.trans ?_, h.depth⟩
  change inputEnv (tape n b R) ((l*2+t)*(b+2)+j) = (fieldNat b a t).testBit j
  obtain ⟨word,bit⟩ := lane_unpack (l*2+t) hj
  obtain ⟨slot,field⟩ := lane_unpack l ht
  rw [inputEnv, tape, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hlt),
    List.getElem_ofFn]
  simp only [word,bit,slot,field,he,Option.getD_some]

private theorem val_nat_bits (ρ : Env) (w x : Nat) :
    Words.val ρ w (fun j => .lit (x.testBit j)) = x % 2^w := by
  induction w with
  | zero => rw [Words.val, Nat.pow_zero]; omega
  | succ w ih =>
    rw [Words.val, ih, Words.Expr.eval, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ,
      Nat.mod_mul]
    by_cases h : x / 2^w % 2 = 1
    · simp [h]
    · simp [show x / 2^w % 2 = 0 by omega]

private theorem tape_entry (hr : Rep v (inputEnv (tape n b R)) (inputN n b) 0
    (inputN n b) id Words.Expr.var) (hl : l < n+n*n+n*n*n) (he : fractionAt n R l = a)
    (ha : ShortEntry b a) (hpos : 0 < a.den) :
    Entry v (inputEnv (tape n b R)) (inputN n b) 0 b (portAt b l) a := by
  refine ⟨⟨_, tape_field hr hl he (by decide : 0 < 2),
    sval_literal _ (alu_fits (Nat.succ_pos _) (MixedDag.port_signed ha.1))⟩,
    ⟨_, tape_field hr hl he (by decide : 1 < 2), ?_⟩, hpos⟩
  change Words.val _ (b+2) (fun j => .lit (a.den.testBit j)) = a.den
  rw [val_nat_bits, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt ha.2 (Nat.pow_lt_pow_right (by decide) (by omega))

theorem tape_inputs (h : SmallInput n b R) (hp : Presents n R F)
    (hr : Rep v (inputEnv (tape n b R)) (inputN n b) 0 (inputN n b) id Words.Expr.var) :
    Inputs v (inputEnv (tape n b R)) (inputN n b) 0 n b (pins n b) R := by
  constructor
  · intro i hi
    exact tape_entry (l := i) hr (by omega) (by rw [fractionAt, ite_eq_left hi])
      (h.source i hi) (hp.source i hi).1
  · intro i hi j hj
    have := lane_bound hi hj
    refine tape_entry (l := n+(i*n+j)) hr (by omega) ?_ (h.linear i hi j hj) (hp.linear i hi j hj).1
    obtain ⟨d,r⟩ := lane_unpack i hj
    rw [fractionAt, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, d, r]
  · intro i hi j hj k hk
    have := lane_bound (lane_bound hi hj) hk
    refine tape_entry (l := n+n*n+((i*n+j)*n+k)) hr (by omega) ?_
      (h.quad i hi j hj k hk) (hp.quad i hi j hj k hk).1
    obtain ⟨d,r⟩ := lane_unpack (i*n+j) hk
    obtain ⟨d',r'⟩ := lane_unpack i hj
    rw [fractionAt, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    simp only [d,r,d',r']

#print axioms tape_length
#print axioms tape_inputs

end CCV.MixedClear
