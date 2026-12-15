import CCV.FullGraph.Bounds

namespace CCV.MixedUniform
open Replay FullGraph FullGraph.Packet
open Encoding.Extra.Mixed (Data execute)
open MixedRoots (Root)

/-- The external bit table has a fixed polynomial cap `a`. The maker of
    each output address, the gate generator, and the constants below are
    independent of all dimensions, query symbols, and data. -/
def Bound (a e d : Nat) (f g : Gen) (u v l w r s b : Nat) : Prop :=
  ∀ m P k (hn : 3 ≤ k+1), m ≤ (P+(k+1)+2)^a →
    let C := net hn e d m P
    let out := pins hn e d m P
    let z := pack m P k
    let W := w * sizeBits z
    let T := target P (k+1)
    C.inputs = MixedInput.inputs m P (k+1) ∧ C.size ≤ (P+(k+1)+2)^u ∧
    sizeBits z ≤ l * sizeBits (P+(k+1)) ∧
    (P < Capacity.blocks P ^ 3 ∧ (Capacity.blocks P-1)^3 ≤ P) ∧
    (∀ i, i < C.size → C.depth i ≤ v*T) ∧
    Implements g (parameter z) C W (s*W+1) ∧
    (∀ q : Root P (k+1), RunsAt f g z W (r*W+1) (s*W+1) (v*T) (b*T) C (q.locate out) (request q)) ∧
    ∀ x : Data m P (k+1),
      let read := C.eval (List.ofFn x.bits)
      (read out.flag = false ↔ execute x = none) ∧ ∀ q : Root P (k+1),
        (read out.flag && read (q.locate out)) = true ↔ ∃ y, execute x = some y ∧ q.Matches y

variable {a e c d k m P : Nat}

theorem rejects (hn : 3 ≤ k+1) (hb : Budget e c) (hd : Depth c d) (x : Data m P (k+1)) :
    (net hn e d m P).eval (List.ofFn x.bits) (pins hn e d m P).flag = false ↔ execute x = none := by
  have he := (visible hn hb hd m (Root.flag (P := P))).2 (List.ofFn x.bits)
  simp only [Root.locate] at he
  rw [he,flag hn e x]

theorem bounded (a : Nat) (hb : Budget e c) (hd : Depth c d) :
    Bound a e d (addressGen e d) (gateGen e d) (power a*6*rank e d) (d * power a ^ 4)
      (6*power a) (wordFactor e d) (selector e d).pin.regs (program e d).body.regs (charge e d a) := by
  intro m P k hn hm C out z W T
  have h : d * order m P (k+1) ≤ d * power a^4 * T := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (order_le hm)
  refine ⟨rfl, size_le hn e d hm, bits_le hm, Capacity.blocks_spec P, ?_,
    (runs hn hb hd m (Root.flag (P := P))).machine, ?_, ?_⟩
  · exact fun _ hi => Nat.le_trans (BooleanGraph.bounded_depth _ hi) h
  · exact fun q => (runs hn hb hd m q).mono h (work_le e d hm)
  · exact fun x => ⟨rejects hn hb hd x,correct hn hb hd x⟩

/-- The mixed-network theorem. The same pair of controls covers flag,
    type and value requests. `answer` tests the flag before reading a bit. -/
theorem mixed (a : Nat) :
    ∃ (e c d : Nat) (hb : Budget e c) (hd : Depth c d) (f g : Gen) (u v l w r s b : Nat),
      Bound a e d f g u v l w r s b ∧
      ∀ m P k (hn : 3 ≤ k+1) (x : Data m P (k+1)) (q : Root P (k+1)),
        answer hn hb hd m q (List.ofFn x.bits) = some true ↔
          ∃ y, execute x = some y ∧ q.Matches y := by
  obtain ⟨e,c,hb⟩ := budget
  obtain ⟨d,hd⟩ := depth c
  exact ⟨e,c,d,hb,hd,_,_,_,_,_,_,_,_,_,bounded a hb hd,fun _ _ _ hn x q => answer_iff hn hb hd x q⟩

#print axioms rejects
#print axioms bounded
#print axioms mixed

end CCV.MixedUniform
