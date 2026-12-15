import CCV.Four.Interface

namespace CCV.Four

open CCV.Model CCV.Lift

/-- The bound includes every earlier output, even after its consumption. -/
theorem history_bound {n : Nat} (hn : 3 ≤ n) {x : Nat → Bool} {gs : List (Gate n)}
    {d : Store (Cert n)} (h : History Gate.refs (Step x) gs d)
    {m : Nat} (hm : 0 < m) (hg : gs.countP Mixed.fee ≤ m^3)
    {p : Nat} {c : Cert n} (hc : d.out p = some c) {t : Rat} (ht : t ∈ c.losses) :
    (2 : Rat)^18 * t < (9/8 : Rat)^(4096*m) :=
  peak_bound hn h.evolution hm hg ((h.mem_saved c).mpr ⟨p, hc⟩) ht

#print axioms delta_pairs
#print axioms full_iff
#print axioms charge_slots
#print axioms Full.div_superadd
#print axioms Full.b_superadd
#print axioms full_atom
#print axioms full_full
#print axioms Wire.four
#print axioms Wire.leading
#print axioms Wire.fork_replacement
#print axioms Raw.conserved
#print axioms Raw.replacement
#print axioms Raw.mixed
#print axioms history_bound
#print axioms MatrixFormulas.slotLaws

end CCV.Four
