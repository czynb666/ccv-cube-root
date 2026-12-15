import CCV.NamedGraph.Readout

namespace CCV.NamedGraph
open Encoding.Extra Encoding.Extra.Named Replay SeriesDag.Encoded

private theorem counts (m w n : Nat) :
    m+w+n ≤ tape m w n ∧ dataLen m w n ≤ 7 * tape m w n ∧
    channels w n ≤ 2 * tape m w n := by
  let k := size m w n
  have hp : 0 < k := Nat.succ_pos _
  have hh := Nat.le_mul_of_pos_left (2+w+n+n) hp
  have hm := Nat.mul_le_mul_left k (show w+n ≤ 2+w+n+n by omega)
  rw [Nat.mul_comm k (w+n)] at hm
  change m+w+n ≤ m+k*(2+w+n+n) ∧ (w+n)*(3+(k+1)+(k+1))+m ≤ 7*(m+k*(2+w+n+n)) ∧
    2*(w+n) ≤ 2*(m+k*(2+w+n+n))
  simp only [Nat.mul_add (w+n), Nat.mul_one]
  omega

private theorem log_bound_aux (L i : Nat) (hi : i ≤ 8 * (L+2)) :
    i.log2 + 1 ≤ sizeBits L + 3 := by
  have h : L+2 < 2^sizeBits L := Nat.lt_log2_self
  by_cases hz : i = 0
  · rw [hz, show Nat.log2 0 = 0 by decide]; omega
  change i.log2 < sizeBits L + 3
  rw [Nat.log2_lt hz, Nat.pow_add]
  omega

private theorem heights (m w n : Nat) :
    let L := tape m w n
    height m w n + 1 ≤ 87 * sizeBits L ∧ (channels w n).log2 + 3 ≤ 6 * sizeBits L ∧
      sizeBits (dataLen m w n) ≤ 4 * sizeBits L := by
  intro L
  obtain ⟨ha,hb,hc⟩ := counts m w n
  have hp : 0 < sizeBits L := Nat.succ_pos _
  have hx := log_bound_aux L (m+w+n) (by omega)
  have hy := log_bound_aux L (channels w n) (by omega)
  have hz := log_bound_aux L (dataLen m w n+2) (by omega)
  unfold height size width
  change _ ∧ _ ∧ (dataLen m w n + 2).log2 + 1 ≤ _
  omega

private theorem slot_bound {L d : Nat} (h : d+1 ≤ 87 * sizeBits L) :
    Sharing.slots d ≤ (L+2)^174 := by
  have hu : 2^sizeBits L ≤ (L+2)^2 := by
    rw [sizeBits, Nat.pow_succ, Nat.pow_two]
    exact Nat.mul_le_mul (Nat.log2_self_le (by omega)) (by omega)
  unfold Sharing.slots
  refine Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.pow_le_pow_right (by decide) h) ?_)
  rw [Nat.mul_comm 87, Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left hu 87) (Nat.le_of_eq (Nat.pow_mul (L+2) 2 87).symm)

private theorem pair_bound {L x y u v : Nat} (h : x ≤ (L+2)^u) (g : y ≤ (L+2)^v) :
    x+y ≤ (L+2)^(max u v+1) := by
  have ha := Nat.le_trans h (Nat.pow_le_pow_right (by omega) (Nat.le_max_left u v))
  have hb := Nat.le_trans g (Nat.pow_le_pow_right (by omega) (Nat.le_max_right u v))
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.add_le_add ha hb) (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))

private theorem small {L x : Nat} (h : x ≤ 16*(L+2)) : x ≤ (L+2)^5 := by
  rw [Nat.pow_succ]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ L+2 by omega) 4))

theorem polynomial : ∃ k, ∀ m w n s, (net m w n s).size ≤ (tape m w n + 2)^k := by
  obtain ⟨k,hk⟩ := graph_polynomial
  let K := max (max 5 (5+174)+1) (5*k) + 1
  let H := max K (max 5 174+1) + 1
  refine ⟨(max H 0 + 1) + H, ?_⟩
  intro m w n s
  let L := tape m w n
  obtain ⟨_,hd,hq⟩ := counts m w n
  obtain ⟨hf,ht,_⟩ := heights m w n
  have ha : (front m w n s).size ≤ (L+2)^(max 5 (5+174)+1) := by
    rw [front, Encoding.Circuit.dag_size, bus, List.length_ofFn]
    apply pair_bound (small (by omega))
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (small (by unfold lanes; omega)) (slot_bound hf)
  have hb : (core m w n s).size ≤ (L+2)^(5*k) := by
    rw [Nat.pow_mul]
    have h : dataLen m w n + 2 ≤ (L+2)^5 := small (by omega)
    exact Nat.le_trans (hk (bits m w n) (rows w n) m s) (Nat.pow_le_pow_left h k)
  have hc : (lastDag (channels w n)).size ≤ (L+2)^(max 5 174+1) := by
    rw [lastDag, Encoding.Circuit.dag_size, List.length_singleton, Nat.one_mul]
    exact pair_bound (small (by omega)) (slot_bound (by unfold L; omega))
  have hr : (raw m w n s).size ≤ (L+2)^H := pair_bound (pair_bound ha hb) hc
  have hu : BooleanGraph.height (raw m w n s) (limit m w n s) ≤ (L+2)^H :=
    Nat.le_trans (Nat.min_le_right _ _) hr
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (pair_bound hu (Nat.le_refl 1 : 1 ≤ (L+2)^0)) hr

def factor := depthFactor * 64 + 100

theorem latency (m w n s : Nat) :
    limit m w n s ≤ 4097 * Capacity.blocks s * (factor * sizeBits (tape m w n)^3) := by
  let L := tape m w n
  let c := 4097 * Capacity.blocks s
  have hc : 0 < c := Nat.mul_pos (by decide) (Capacity.blocks_pos s)
  have hp : 0 < sizeBits L := Nat.succ_pos _
  have hx : sizeBits L ≤ sizeBits L^3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hp (show 1 ≤ 3 by decide)
  obtain ⟨hf,ht,hg⟩ := heights m w n
  have ha : cost m w n s ≤ c * (depthFactor * 64 * sizeBits L^3) := by
    have hu := Nat.pow_le_pow_left hg 3
    rw [Nat.mul_pow] at hu
    rw [Nat.mul_assoc depthFactor]
    exact Nat.le_trans (graph_depth (bits m w n) (rows w n) m s)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu))
  have he := Nat.le_mul_of_pos_left (100 * sizeBits L^3) hc
  change limit m w n s ≤ c * (factor * sizeBits L^3)
  rw [factor, Nat.add_mul, Nat.mul_add, limit, bodyD]
  unfold L at *
  omega

/-- A single pair of physical pins, with the assignment, time and wire supplied as data. -/
theorem fixed_family : ∃ k, ∀ m w n s,
    let L := tape m w n
    let C := net m w n s
    C.inputs = L ∧ C.size ≤ (L+2)^k ∧ flag m w n s < C.size ∧ result m w n s < C.size ∧
    (∀ i, i < C.size → C.depth i ≤ 4097 * Capacity.blocks s * (factor * sizeBits L^3)) ∧
    ∀ xs, solve m w n s xs = BooleanInput.OrderedPairs.value m w n s xs := by
  obtain ⟨k,hk⟩ := polynomial
  refine ⟨k,?_⟩
  intro m w n s L C
  let dummy : Data m w n := ⟨fun _ => false⟩
  exact ⟨rfl,hk _ _ _ _,(flag_spec dummy s).1,(result_spec dummy s).1,
    fun _ hi => Nat.le_trans (BooleanGraph.bounded_depth _ hi) (latency m w n s), solve_eq _ _ _ _⟩

#print axioms polynomial
#print axioms latency
#print axioms fixed_family

end CCV.NamedGraph
