import CCV.MixedStatic.Base
import CCV.MixedCoefficients.Ports

namespace CCV.MixedStatic
open Sharing MixedSeries MixedBridge MixedClear SeriesDag MixedCoefficients.Ports

/-- The two parallel blocks only return addresses. Neither the fraction nor
    the trace is an input to the builder. -/
def pairBitsB (B N : Nat) (f : Bool → Nat → Build Nat) : Build Port :=
  pairB (parB (B+2) N (f false)) (parB (B+2) N (f true))

def pairBitsN (B N : Nat) := (B+2)*N + (B+2)*N

@[simp] theorem pairBits_size (B N : Nat) (f : Bool → Nat → Build Nat) (z : Nat) :
    (pairBitsB B N f z).size = pairBitsN B N := rfl

theorem pairBits_addr (B N : Nat) (f : Bool → Nat → Build Nat) (z l : Nat) :
    (pairBitsB B N f z).out.num l = (f false l (z+l*N)).out ∧
    (pairBitsB B N f z).out.den l = (f true l (z+(B+2)*N+l*N)).out := ⟨rfl,rfl⟩

variable {v : Trace} {ρ : Env} {B N z d : Nat} {x : Fraction} {f : Bool → Nat → Build Nat}

/-- The guard bit also lets `pair_spec` read the unsigned field as a
    nonnegative signed word before converting it to `Entry.den`. -/
private theorem digit_sval (ρ : Env) (hx : ShortEntry B x) (den : Bool) :
    Words.sval ρ (B+2) (fun l => .lit (digit B x den l)) =
      if den then (x.den : Int) else x.num := by
  cases den
  · change Words.sval ρ (B+2) (fun l => .lit ((BitVec.ofInt (B+2) x.num).toNat.testBit l)) = x.num
    rw [BitVec.toNat_ofInt]
    exact sval_literal ρ (alu_fits (Nat.succ_pos _) (MixedDag.port_signed hx.1))
  · have hd : (x.den : Int).natAbs ≤ 2^B := by rw [Int.natAbs_natCast]; exact hx.2
    have h := sval_literal ρ (alu_fits (Nat.succ_pos _) (MixedDag.port_signed hd))
    rw [Series.radix, ← Int.natCast_emod, Int.toNat_natCast, ← BitVec.toNat_ofNat] at h
    exact h

theorem pairBits_spec (hp : 0 < x.den) (hx : ShortEntry B x)
    (hf : ∀ den l, l < B+2 → ∀ a, z ≤ a → Spec v a (f den l) N
      (fun r => Bit v ρ (a+N) d r (.lit (digit B x den l)))) :
    Spec v z (pairBitsB B N f) (pairBitsN B N)
      (fun p => Entry v ρ (z+pairBitsN B N) d B p x) := by
  have word (den : Bool) (s : Nat) (hs : z ≤ s) :
      Spec v s (parB (B+2) N (f den)) ((B+2)*N) (fun r =>
        Z v ρ (s+(B+2)*N) d (B+2) r (if den then (x.den : Int) else x.num)) := by
    have bits : Spec v s (parB (B+2) N (f den)) ((B+2)*N) (fun r =>
        Rep v ρ (s+(B+2)*N) d (B+2) r (fun l => .lit (digit B x den l))) := by
      apply Spec.par (fun l r => Bit v ρ (s+(B+2)*N) d r (.lit (digit B x den l)))
      intro l hl
      apply (hf den l hl _ (Nat.le_trans hs (Nat.le_add_right s (l*N)))).map
      exact fun _ h => h.mono (Mantissa.end_lane hl s N) (Nat.le_refl _)
    exact bits.map fun _ h => ⟨_,h,digit_sval ρ hx den⟩
  exact pair_spec (D := 0) (E := 0) hp (word false z (Nat.le_refl _))
    (word true _ (Nat.le_add_right _ _))

theorem pairBitsN_poly {B N : Nat → Nat} (hb : Poly B) (hn : Poly N) :
    Poly (fun i => pairBitsN (B i) (N i)) := by
  have hw := (hb.add (Poly.const 2)).mul hn
  exact hw.add hw

#print axioms pairBits_size
#print axioms pairBits_addr
#print axioms pairBits_spec
#print axioms pairBitsN_poly

end CCV.MixedStatic
