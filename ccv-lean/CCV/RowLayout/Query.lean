import CCV.RowLayout.Readout
import CCV.Sharing.Cursor

namespace CCV.RowLayout
open Sharing Replay

/-- Select the logical layer, entry and local gate by division. Only one
    path in the selected expression patch is visited by `Cursor.walk`. -/
def lookupGate (a : Layers) (i : Nat) : Gate :=
  if i < a.inputs then .inp i else
    let r := i - a.inputs
    let t := r / a.stride
    let u := r % a.stride / slots a.height
    let j := r % a.stride % slots a.height
    Cursor.walk (Cursor.view (a.wire a.inputs id)) a.height (a.body t u) (a.base t u) j

theorem lookupGate_eq (a : Layers) (i : Nat) : lookupGate a i = a.query i := by
  simp only [lookupGate, Layers.query, Cursor.walk_slot]

def byNumber (w n m cap : Nat) (bits : List Bool) :=
  lookupGate (plan (field w n) n m cap) (num bits)

def number (w n m i : Nat) := word (addrBits (inputs w n m)) i

variable {w n m cap i j : Nat}

theorem number_fit (hi : i < (circuit w n m cap).size) :
    (number w n m i).length = addrBits (inputs w n m) ∧ num (number w n m i) = i :=
  ⟨length_word _ _, num_word (Nat.lt_of_lt_of_le hi (address_space w n m cap))⟩

theorem number_terminal (w m : Nat) (hi : i < bands n) (hj : j < pitch n) :
    num (number w n m (terminal w n m i j)) = terminal w n m i j :=
  (number_fit (terminal_lt w m 0 hi hj)).2

theorem byNumber_eq (hi : i < (circuit w n m cap).size) :
    byNumber w n m cap (number w n m i) = (circuit w n m cap).gate i := by
  rw [byNumber, (number_fit hi).2, lookupGate_eq]
  exact ((plan (field w n) n m cap).query_eq (plan_valid _ _ _ _) hi).symm

def FitsQuery (W L i : Nat) (g : Gate) : Prop := match g with
  | .lit _ => ∀ q, g.out W q = []
  | .inp a => a < L ∧ ∀ q, num (g.out W q) = a
  | .bin _ a b => a < i ∧ b < i ∧ g.out W none = [] ∧
      num (g.out W (some false)) = a ∧ num (g.out W (some true)) = b

private theorem fits_query {C : Dag} {W : Nat} (hs : C.size ≤ 2^W) (hl : C.inputs ≤ C.size)
    (hi : i < C.size) : FitsQuery W C.inputs i (C.gate i) := by
  cases e : C.gate i with
  | lit => exact fun _ => rfl
  | inp a =>
    have ha := C.inp_lt hi e
    exact ⟨ha, fun _ => num_word (Nat.lt_of_lt_of_le ha (Nat.le_trans hl hs))⟩
  | bin op a b =>
    have ⟨ha,hb⟩ := C.bin_lt hi e
    have h := Nat.lt_of_lt_of_le hi hs
    exact ⟨ha,hb,rfl,num_word (Nat.lt_trans ha h),num_word (Nat.lt_trans hb h)⟩

theorem byNumber_spec (hi : i < (circuit w n m cap).size) :
    let g := byNumber w n m cap (number w n m i)
    g.tag = ((circuit w n m cap).gate i).tag ∧
    FitsQuery (addrBits (inputs w n m)) (inputs w n m) i g := by
  obtain ⟨hl,hs⟩ := size_exact w n m cap
  dsimp only
  rw [byNumber_eq hi]
  refine ⟨rfl, ?_⟩
  have h := fits_query (address_space w n m cap) (by rw [hl,hs]; omega) hi
  rwa [hl] at h

/-- The input prefix and internal gates are charged to the same machine.
    This is an interface, not an existence assertion for a finite `Gen`. -/
theorem implements_iff (w n m cap space : Nat) (g : Gen) (params : List Bool) :
    Implements g params (circuit w n m cap) (addrBits (inputs w n m)) space ↔
      ∀ i, i < inputs w n m + cost w n m → GateRuns g params (addrBits (inputs w n m))
        space i (byNumber w n m cap (number w n m i)) := by
  obtain ⟨hl, hs⟩ := size_exact w n m cap
  have hb := address_space w n m cap
  constructor
  · intro h i hi
    rw [← hs] at hi
    rw [byNumber_eq hi]
    exact h.generator i hi
  · intro run
    refine ⟨hb, Nat.le_trans (by rw [hl, hs]; omega) hb, ?_⟩
    intro i hi
    have he := run i (by rwa [← hs])
    rwa [byNumber_eq hi] at he

#print axioms number_terminal
#print axioms byNumber_eq
#print axioms byNumber_spec
#print axioms implements_iff

end CCV.RowLayout
