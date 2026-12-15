import CCV.NamedCursor.Layers

namespace CCV.NamedCursor.Packet
open NamedGraph Replay Generator

/-- The finite controls and all constants precede the dimensions. Both
    phases use exactly the same parameter tape and word width. -/
def Bound (f g : Gen) (e k r c u : Nat) : Prop :=
  ∀ m w n s,
    let L := tape m w n
    let z := pack m w n s
    let p := parameter z
    let W := k * sizeBits z
    let C := net m w n s
    C.inputs = L ∧ C.size ≤ (L+2)^e ∧ sizeBits z ≤ 6 * sizeBits L ∧
    (s < Capacity.blocks s ^ 3 ∧ (Capacity.blocks s - 1)^3 ≤ s) ∧
    (∀ i, i < C.size → C.depth i ≤ 4097 * Capacity.blocks s * (factor * sizeBits L^3)) ∧
    Implements g p C W (c*W+1) ∧
    ∀ t : Bool,
      let i := Roots.request m w n s t
      let j := pin m w n s t
      j < C.size ∧ num (word W i) = i ∧ num (word W j) = j ∧
      Run f.step f.cost (r*W+1) (f.start p none (word W i)) (f.stop .inp (word W j)) ∧
      ∀ xs : List Bool,
        let init := Boot.start f g p (word W i)
        ∃ time, Run.iter (Boot.next p xs) init time = some (.eval (final g (word W j) (C.eval xs j))) ∧
          Run.peak (Boot.next p xs) Boot.live init time ≤ max (r*W+1) (W+(c*W+1)+4*limit m w n s) ∧
          Boot.workspace p xs init time ≤ u * Capacity.blocks s * sizeBits L^3

private theorem package (a : MuxCursor.Code)
    (ha : ∀ m w n s i, i < (net m w n s).size → a.Spec (pack m w n s) i ((net m w n s).gate i)) :
    ∃ e, Bound plan.top.pin.gen a.gen e (Bootstrap.exponent a plan.top plan.rank)
      plan.top.pin.regs a.body.regs (Bootstrap.coefficient a plan.top plan.rank 6 1) := by
  obtain ⟨e,poly⟩ := NamedGraph.polynomial
  refine ⟨e,?_⟩
  intro m w n s L z p W C
  have hs := plan.copies_size (pack m w n s)
  have hx := plan.copies_inputs (pack m w n s)
  rw [net_eq] at hs hx
  have impl := Bootstrap.implements a plan.top plan.rank hs hx (ha m w n s)
  refine ⟨rfl,poly m w n s,short ..,Capacity.blocks_spec s,
    fun i hi => Nat.le_trans (BooleanGraph.bounded_depth _ hi) (latency m w n s),impl,?_⟩
  intro t i j
  have hi : i < (z+2)^plan.rank := Nat.lt_of_lt_of_le (request_lt m w n s t)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..))
  obtain ⟨fi,fj,run,_⟩ := Bootstrap.startup a plan.top plan.rank hi (top_eq m w n s t)
  have hj := pin_lt m w n s t
  refine ⟨hj,num_word fi,num_word fj,run,?_⟩
  intro xs init
  obtain ⟨time,he,hp,hw⟩ := Boot.evaluate (B := Bootstrap.work a plan.top plan.rank z (limit m w n s))
    run impl xs hj (Nat.le_max_left ..) (Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (BooleanGraph.bounded_depth _ hj)) _) (Nat.le_max_right ..))
  exact ⟨time,he,hp,Nat.le_trans hw (Bootstrap.work_le_of_bits a plan.top plan.rank s
    (short m w n s) (Nat.le_of_eq (Nat.one_mul _).symm))⟩

theorem bounded : ∃ e, Bound plan.top.pin.gen plan.copies.gen e
    (Bootstrap.exponent plan.copies plan.top plan.rank) plan.top.pin.regs plan.copies.body.regs
    (Bootstrap.coefficient plan.copies plan.top plan.rank 6 1) := package plan.copies net_gate

/-- One fixed named-tape family, with the two designated roots, including
    invalid inputs and arbitrary capacities. `decideTape` uses the smaller
    raw graph while `Bound` also certifies the layered circuit itself. -/
theorem named : (∃ f g e k r c u, Bound f g e k r c u) ∧
    ∀ m w n s xs, decideTape m w n s xs = BooleanInput.OrderedPairs.value m w n s xs := by
  obtain ⟨e,h⟩ := bounded
  exact ⟨⟨_,_,e,_,_,_,_,h⟩,decideTape_eq⟩

#print axioms bounded
#print axioms named

end CCV.NamedCursor.Packet
