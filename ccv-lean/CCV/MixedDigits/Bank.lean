import CCV.MixedDigits.Width
import CCV.MixedCoefficients.PortSource
import CCV.MixedCoefficients.PortTree
import CCV.MixedStatic.Address

namespace CCV.MixedDigits
open Sharing MixedClear MixedCoefficients MixedCoefficients.Ports MixedSeries SeriesDag

structure Bank where
  zero : Port
  one : Port
  dim : Port
  scale : Port

structure Ready (v : Trace) (ρ : Env) (s d B n j : Nat) (a : Bank) : Prop where
  zero : Entry v ρ s d B a.zero fzero
  one : Entry v ρ s d B a.one fone
  dim : Entry v ρ s d B a.dim (fnat n)
  scale : Entry v ρ s d B a.scale (fscale j)

variable {v : Trace} {ρ : Env} {s d B n j : Nat} {a : Bank}

theorem Ready.mono {t e : Nat} (ha : Ready v ρ s d B n j a) (hs : s ≤ t) (hd : d ≤ e) :
    Ready v ρ t e B n j a :=
  ⟨ha.zero.mono hs hd, ha.one.mono hs hd, ha.dim.mono hs hd, ha.scale.mono hs hd⟩

/-- No large modulus is evaluated in the generator, even to encode the short dimension. -/
def shortB (B x : Nat) : Build Bus := parB (B+2) 1 fun i => treeLitB (x.testBit i)

theorem short_spec {x : Nat} (hx : x ≤ 2^B) :
    Spec v s (shortB B x) (B+2) (fun r => Z v ρ (s+(B+2)) d (B+2) r x) := by
  have h : (x : Int).natAbs ≤ 2^B := by simpa using hx
  have he : shortB B x = zlitB (B+2) x := by
    have lt : x < 2^(B+2) := by rw [Nat.pow_add]; have := Nat.two_pow_pos B; omega
    simp only [shortB, zlitB, Series.radix, ← Int.natCast_emod, Nat.mod_eq_of_lt lt,
      Int.toNat_natCast]
  rw [he]
  exact zlit_spec (Nat.succ_pos _) (MixedDag.port_signed h)

private def assemble (B n : Nat) (pwr : Build Port) : Build Bank :=
  seqB MixedStatic.zeroPortB fun z =>
  seqB (shortB B 1) fun u =>
  seqB (shortB B n) fun r =>
  seqB pwr fun p => pureB ⟨z, ⟨u, z.den⟩, ⟨r, z.den⟩, p⟩

def bankB (B n j : Nat) := assemble B n (scaleB B j)

def bankN (B j : Nat) := 2 + ((B+2) + ((B+2) + scaleN B j))

@[simp] theorem bank_size (B n j s : Nat) : (bankB B n j s).size = bankN B j := by
  simp only [bankB, assemble, seqB, shortB, parB, Nat.mul_one, scale_size, pureB, Nat.add_zero]
  rfl

private theorem assemble_spec {N D : Nat} {pwr : Build Port} (hn : n ≤ 2^B)
    (hpwr : ∀ z, Spec v z pwr N (fun p => Entry v ρ (z+N) D B p (fscale j))) :
    Spec v s (assemble B n pwr) (2+((B+2)+((B+2)+N))) (fun a =>
      Ready v ρ (s+(2+((B+2)+((B+2)+N)))) D B n j a) := by
  unfold assemble
  refine Spec.seq (MixedStatic.zeroPort_spec (ρ := ρ) (d := 0) (B := B)) ?_
  intro z hz
  refine Spec.seq (short_spec (ρ := ρ) (d := 0) (x := 1) (Nat.two_pow_pos B)) ?_
  intro u hu
  refine Spec.seq (short_spec (ρ := ρ) (d := 0) hn) ?_
  intro r hr
  refine Spec.seq (m := 0) (hpwr _) ?_
  intro p hp
  apply Spec.pure
  rw [← Nat.add_assoc s, ← Nat.add_assoc (s+2), ← Nat.add_assoc (s+2+(B+2))]
  have le₁ := Nat.le_add_right (s+2+(B+2)+(B+2)) N
  have le₂ := Nat.le_trans (Nat.le_add_right (s+2+(B+2)) (B+2)) le₁
  have hz' := hz.mono (Nat.le_trans (Nat.le_add_right (s+2) (B+2)) le₂) (Nat.zero_le D)
  exact ⟨hz', ⟨hu.mono le₂ (Nat.zero_le _), hz'.den, Nat.zero_lt_one⟩,
    ⟨hr.mono le₁ (Nat.zero_le _), hz'.den, Nat.zero_lt_one⟩, hp⟩

theorem bank_spec (hb : n + 4*j ≤ B) : Spec v s (bankB B n j) (bankN B j)
    (fun a => Ready v ρ (s+bankN B j) (scaleD j) B n j a) := by
  have hn : n ≤ 2^B := Nat.le_trans (by omega : n ≤ B) (Nat.le_of_lt Nat.lt_two_pow_self)
  refine assemble_spec (N := scaleN B j) hn fun z => ?_
  simpa only [Nat.zero_add] using scale_spec (ρ := ρ) (v := v) (s := z) (d := 0) (j := j)
    (by omega : 4*j ≤ B)

theorem bankN_poly {B j : Nat → Nat} (hb : Poly B) (hj : Poly j) :
    Poly (fun l => bankN (B l) (j l)) := by
  have hw := hb.add (Poly.const 2)
  exact (Poly.const 2).add (hw.add (hw.add (scaleN_poly hb hj)))

#print axioms short_spec
#print axioms bank_spec
#print axioms bankN_poly
end CCV.MixedDigits
