import CCV.MixedCoefficients.Rows

namespace CCV.MixedCoefficients
open CCV.MixedTensor CCV.MixedSeries CCV.MixedBridge CCV.Slots.Mix CCV.Sharing
open CCV.Spin.Coordinates (Data decode)

variable {k : Nat}

/-- The numerical input is just the signed words of the old grid. The row
    description can equally well be a lookup from a padded row bank. -/
def entries (p j P : Nat) (u : Nat → WordsIn k) (read : Nat → Option (Node (k+1))) :=
  onFlat P k fun t i c => row j (fun a => load p (u a)) P t i c (read i)

def fractions (p j : Nat) (nodes : List (Node (k+1))) (u : Nat → WordsIn k) (P : Nat) :
    System Fraction :=
  let f := entries p j P u fun i => nodes[i]?
  ⟨fun i => (f i).u, fun i => (f i).A, fun i => (f i).Q⟩

def entryBits (k p b h : Nat) := rowBits k (loadBits k p b) h

theorem entryBits_poly {k p b h : Nat → Nat} (hk : Poly k) (hp : Poly p) (hb : Poly b)
    (hh : Poly h) : Poly (fun i => entryBits (k i) (p i) (b i) (h i)) :=
  rowBits_poly hk (loadBits_poly hk hp hb) hh

variable {p j P b h L i : Nat} {nodes : List (Node (k+1))} {u : Nat → WordsIn k}
  {y : Nat → Data k}

theorem entry_at (hn : 3 ≤ k+1) (htop : Lift.Topo nodes) (hj : j ≤ h)
    (hold : ∀ a, a < nodes.length → Stored p b (u a) (y a))
    (hi : i < L*(P*(k+1))) :
    GoodSlice (entryBits k p b h) (entries p j P u (fun a => nodes[a]?) i)
      (slice (system hn (scale j) nodes y P) i) := by
  have hP : 0 < P := Nat.pos_of_ne_zero fun e => by simp [e] at hi
  obtain ⟨t, r, c, _, hr, hc, rfl⟩ := address_cases hP hi
  rw [system_at hr hc, entries, onFlat_at _ hr hc]
  apply good_row hn hj hr
  intro a ha
  have ha' := htop r _ ha a (by simp [Lift.Row.refs])
  exact good_load (hold a (Nat.lt_trans ha' (List.getElem?_eq_some_iff.mp ha).1))

/-- Neither the number of orders nor the number of rows enters the entry width. -/
theorem certify (hn : 3 ≤ k+1) (htop : Lift.Topo nodes) (hj : j ≤ h)
    (hold : ∀ a, a < nodes.length → Stored p b (u a) (y a)) (P L : Nat) :
    let n := L*(P*(k+1))
    let R := fractions p j nodes u P
    Presents n R (system hn (scale j) nodes y P) ∧ SmallInput n (entryBits k p b h) R := by
  have H := fun i hi => entry_at (P := P) (L := L) (i := i) hn htop hj hold hi
  exact ⟨⟨fun i hi => (H i hi).u.rep, fun i hi r _ => ((H i hi).A r).rep,
          fun i hi r _ s _ => ((H i hi).Q r s).rep⟩,
         ⟨fun i hi => (H i hi).u.small, fun i hi r _ => ((H i hi).A r).small,
          fun i hi r _ s _ => ((H i hi).Q r s).small⟩⟩

theorem Good.num_pos {q : Fraction} {x : Rat} (hq : Good b q x) (hx : 0 < x) :
    0 < q.num := by
  apply Rat.intCast_pos.mp
  rw [← hq.rep.2]
  exact Rat.mul_pos hx (Rat.natCast_pos.mpr hq.rep.1)

/-- For a stage even the numerator tests of `finv` at both divisors of
    `mlinv` and at the determinant in `minv` are statically justified. -/
theorem stage_divisors {hn : 3 ≤ k+1} {g : Nat} {r D e : Rat}
    (H : Stage hn r nodes y L g D e) (hi : i < nodes.length)
    (hold : Stored p b (u i) (y i)) :
    0 < (load p (u i)).a.num ∧ 0 < (mdet (load p (u i))).num := by
  have pd := ((H.common hi).definite H.budget.pos H.budget.err H.budget.depth (H.spectra i hi).1).1
  rw [saved hn r y L H.topo hi] at pd
  have hp := good_load hold
  exact ⟨hp.a.num_pos ((rep hn).a_pos pd), hp.det.num_pos ((rep hn).det_pos pd)⟩

#print axioms certify
#print axioms entryBits_poly
#print axioms stage_divisors

end CCV.MixedCoefficients
