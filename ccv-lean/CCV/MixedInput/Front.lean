import CCV.MixedInput.Signals
import CCV.RowLayout.Query

namespace CCV.MixedInput
open Sharing Words Encoding.Extra.Mixed

/-- A relocatable circuit fragment. Its input wires need not form a
    contiguous block in the larger computation. -/
def outlet (m n N z : Nat) : RowLayout.Grid := fun i j =>
  root (z + (rounds m n N + 1) * (width n * slots (height m n N)) +
    index n i j * slots (height m n N)) (height m n N)

def frontB (m n N : Nat) (src : Bus) : Build RowLayout.Grid := fun z =>
  let P := (plan m n N).build src (steps m n N) z
  ⟨P.size, P.gate, outlet m n N z⟩

variable {m n N i j z d : Nat} {b : Data m n N} {v : Trace} {src : Bus}

theorem outlet_pin (m n N : Nat) : outlet m n N (inputs m n N) = pin m n N := rfl

theorem front_spec (hx : Rep v b.env z d (inputs m n N) src Expr.var) :
    Spec v z (frontB m n N src) (cost m n N) fun u =>
      ∀ i, i < bands n → ∀ j, j < pitch n →
        Bit v b.env (z + cost m n N) (d + latency m n N) (u i j) (.lit (output b i j)) := by
  let A := plan m n N
  let t := rounds m n N + 1
  intro he
  obtain ⟨hs, hv, h⟩ := A.build_spec (valid m n N) hx he
  refine ⟨hs, hv, ?_⟩
  intro i hi j hj
  have hreg : reg m n N t i j < A.count (steps m n N) := reg_lt m N _ hi hj
  have relocated : A.wire z src (reg m n N t i j) = outlet m n N z i j := A.wire_row _ _ _ _
  have physical : A.wire A.inputs id (reg m n N t i j) = pin m n N i j := A.wire_row _ _ _ _
  have hu := h _ hreg
  have eq := (A.correct (valid m n N) (List.ofFn b.bits) hreg).2.1
  rw [physical, input_eq] at eq
  rw [relocated] at hu
  exact ⟨hu.lt, hu.eval.trans eq.symm, hu.depth⟩

open Replay

def addrBits (m n N : Nat) := 612 * sizeBits (inputs m n N)
def encodedId (m n N i : Nat) := word (addrBits m n N) i
def query (m n N : Nat) (w : List Bool) := RowLayout.lookupGate (plan m n N) (num w)

theorem encodedId_fit (hi : i < (circuit m n N).size) :
    (encodedId m n N i).length = addrBits m n N ∧ num (encodedId m n N i) = i :=
  ⟨length_word _ _, num_word (Nat.lt_of_lt_of_le hi (address_space m n N))⟩

theorem query_eq (hi : i < (circuit m n N).size) :
    query m n N (encodedId m n N i) = (circuit m n N).gate i := by
  rw [query, (encodedId_fit hi).2, RowLayout.lookupGate_eq]
  exact ((resources m n N).2.2.2 _ hi).2.symm

theorem query_spec (hi : i < (circuit m n N).size) :
    RowLayout.FitsQuery (addrBits m n N) (inputs m n N) i (query m n N (encodedId m n N i)) := by
  rw [query_eq hi]
  have hb : inputs m n N ≤ (circuit m n N).size := Nat.le_add_right _ (cost m n N)
  have hs := address_space m n N
  cases e : (circuit m n N).gate i with
  | lit => exact fun _ => rfl
  | inp a =>
    have ha : a < inputs m n N := (circuit m n N).inp_lt hi e
    exact ⟨ha, fun _ => num_word (Nat.lt_of_lt_of_le ha (Nat.le_trans hb hs))⟩
  | bin op l r =>
    obtain ⟨hl, hr⟩ := (circuit m n N).bin_lt hi e
    have h := Nat.lt_of_lt_of_le hi hs
    exact ⟨hl, hr, rfl, num_word (Nat.lt_trans hl h), num_word (Nat.lt_trans hr h)⟩

/-- This equivalence separates a finite generator from the mathematical
    query function. It does not posit that the latter is free to compute. -/
theorem generator_iff (m n N space : Nat) (g : Gen) (params : List Bool) :
    Implements g params (circuit m n N) (addrBits m n N) space ↔
      ∀ i, i < inputs m n N + cost m n N → GateRuns g params (addrBits m n N) space i
        (query m n N (encodedId m n N i)) := by
  have h := address_space m n N
  constructor
  · intro impl i hi
    rw [query_eq (m := m) (n := n) (N := N) hi]
    exact impl.generator _ hi
  · intro run
    refine ⟨h, Nat.le_trans (Nat.le_add_right _ (cost m n N)) h, ?_⟩
    intro i hi
    have hg := run i hi
    rwa [query_eq hi] at hg

theorem replay_pin {g : Gen} {params : List Bool} {space : Nat}
    (hg : Implements g params (circuit m n N) (addrBits m n N) space)
    (b : Data m n N) (hi : i < bands n) (hj : j < pitch n) :
    let xs := List.ofFn b.bits
    let w := encodedId m n N (pin m n N i j)
    let s := Replay.initial g w
    let bound := 4 * (1152 * sizeBits (inputs m n N)^2) + (addrBits m n N + space)
    ∃ t, Run.iter (step params xs) s t = some (final g w (output b i j)) ∧
      Run.peak (step params xs) Replay.cost s t ≤ bound ∧ workBits params xs s t ≤ 9*bound + 16 := by
  have hp := pin_lt m N hi hj
  exact hg.bounded _ hp (((resources m n N).2.2.2 _ hp).1)

#print axioms front_spec
#print axioms query_eq
#print axioms query_spec
#print axioms generator_iff
#print axioms replay_pin

end CCV.MixedInput
