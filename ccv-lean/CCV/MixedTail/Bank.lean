import CCV.MixedTail.BankWidth
import CCV.MixedTail.Connect

namespace CCV.MixedTail
open Sharing MixedSchedule Slots
open MixedBridge (digits integerTick precision words wordsIn entries lane)

variable {P k j : Nat} {hn : 3 ≤ k+1} {rs : List (Mix.Node (k+1))}
  {f : Tape P (k+1)}

theorem next_word (hj : j < stages P) (hp : rs.length ≤ pad P)
    (hs : AtStage hn P j rs (load f))
    (hz : ∀ i, rs.length ≤ i → load f i = Spin.Coordinates.encode (Spin.scalar 0))
    {t : Nat} (ht : t < coords P (k+1)) :
    words (integerTick P k j rs f) t = digits P k j rs f t := by
  let i : Fin (pad P) := ⟨t/(k+1),(Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr ht⟩
  let c : Fin (k+1) := ⟨t%(k+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
  have he : lane k i c = t := by
    unfold lane i c; simp only [Nat.mul_comm (t/(k+1)),Nat.div_add_mod]
  have hf := digits_fit (Nat.le_of_lt hj) hp hs hz ht
  unfold Series.Signed Series.radix at hf
  simp only [Int.natCast_pow, Int.cast_ofNat_Int] at hf
  rw [← MixedBridge.unmasked_tick hj hp hs hz, ← he, MixedBridge.words_at,
    take_send, MixedBridge.unmasked, he]
  exact BitVec.toInt_ofInt_eq_self (Nat.succ_pos _) hf.1 hf.2

/-- The low words at the actual `codesB` output addresses are valid inputs
    for the next stage, with no intervening gates and no assumed output bound. -/
theorem bank_spec {v : Trace} {ρ : Env} {s h : Nat} {src : MixedSeries.System MixedClear.Port}
    {tapeIn : Bus} (hj : j < stages P) (hp : rs.length ≤ pad P)
    (hs : AtStage hn P j rs (load f))
    (hz : ∀ i, rs.length ≤ i → load f i = Spin.Coordinates.encode (Spin.scalar 0))
    (hf : Route.TapeWires v ρ s h f tapeIn)
    (ha : MixedClear.Inputs v ρ s h (variables P (k+1)) (precision P k) src (entries P k j rs f)) :
    let m := coords P (k+1)
    let L := degree P (k+1)
    let b := precision P k
    let p := bits P (k+1)
    let w := width P (k+1)
    Spec v s (codesB m L b p w src (wordsIn w tapeIn)) (codesN m L b p w) (fun r =>
      MixedDag.ZVec v ρ (s+codesN m L b p w) (h+codesD m L b p w) w m r
        (words (integerTick P k j rs f))) := by
  intro m L b p w
  obtain ⟨hr,hb⟩ := MixedBridge.coefficients (Nat.le_of_lt hj) hp hs
  have ho := (MixedTensor.stage hs (P := pad P) (Nat.le_max_left ..) hp).1
  apply (codes_spec (p := p) hb hr ho ha (MixedBridge.rep_words hf)).map
  intro r hres t ht
  rw [next_word hj hp hs hz ht]
  have hw : w ≤ outWidth m L b p w := by unfold outWidth temp; omega
  exact (hres t ht).narrow (Nat.succ_pos _) hw (digits_fit (Nat.le_of_lt hj) hp hs hz ht)

#print axioms next_word
#print axioms bank_spec

end CCV.MixedTail
