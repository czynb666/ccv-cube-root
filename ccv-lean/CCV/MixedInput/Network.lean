import CCV.MixedInput.Budget
import CCV.MixedInput.Kinds
import CCV.MixedInput.Counts
import CCV.MixedInput.Address

namespace CCV.MixedInput
open Model Words Sharing Encoding.Extra.Mixed

def port (m n N : Nat) (t : RowLayout.Table) (p : Nat) : Nat → Expr
  | 0 => kindBit m n N t p .bit
  | 1 => kindBit m n N t p .plane
  | 2 => .or (kindBit m n N t p .bit) (kindBit m n N t p .plane)
  | r+3 => address start m n N t p r

def accept (m n N : Nat) (t : RowLayout.Table) : Expr :=
  .and (isolate m n N (shapeTest m n N)) (slotsTest m n N t)

def display (m n N : Nat) (t : RowLayout.Table) : RowLayout.Table := fun i j =>
  if i < 2*n then port m n N t i j
  else if i ≤ 3*n then isolate m n N (paid m n N (i-2*n) j)
  else if i ≤ 4*n+1 then isolate m n N (start m n N (i-(3*n+1)) j)
  else accept m n N t

def choices (n i : Nat) := if i < 2*n then 17*n else if i ≤ 3*n then n+1 else 17*n+1
def col (n i k : Nat) := if i < 2*n then k+3 else k

/-- A balanced disjunction of constant digits, with the actual one-hot
    expressions inlined. There is no indirect access to an output bit. -/
def digits (m n N : Nat) (t : RowLayout.Table) (i j : Nat) : Expr :=
  Encoding.anyTree (choices n i) fun k => .and
    (display m n N t i (col n i k)) (.lit (Encoding.Extra.digit k j))

def usedBit (m n N p : Nat) : Expr :=
  Encoding.anyTree n fun i => header m n N i fun r => .lit (decide (p ∈ portList r))

def sourceBit (m n N i : Nat) : Expr :=
  header m n N i fun r => if r.tag = 1 ∧ r.p < m then .var r.p else .lit (decide (r.tag = 3))

/-- The lane q also identifies operand q%2 of record q/2. Routing uses the
    computed binary address, not the syntactic port number in the record. -/
def routed (m n N : Nat) (t : RowLayout.Table) (q : Nat) : Nat → Expr
  | 0 => usedBit m n N q
  | 1 => relay m n N (q/2) (q%2) fun p => display m n N t p 2
  | 2 => sourceBit m n N (q/2)
  | 3 => .and (display m n N t q 2) (.not (usedBit m n N q))
  | j+4 => relay m n N (q/2) (q%2) fun p => digits m n N t p j

def frame (m n N : Nat) (t : RowLayout.Table) (i j : Nat) :=
  if i < 4*n+3 then display m n N t i j
  else if i < 8*n+5 then digits m n N t (i-(4*n+3)) j
  else routed m n N t (i-(8*n+5)) j

/-- Seed, pointer doublings, then the output panel. With no records the two
    prefix counters equal zero and validity tests just the atom dimension. -/
def schedule (m n N : Nat) : Program := fun t i j =>
  if n = 0 then .lit (if i = 2 then decide (3 ≤ N) else decide (i < 2 ∧ j = 0))
  else if t = 0 then seed m n N i j
  else if t ≤ size m n N then RowLayout.compose (2*n) (prev m n N (t-1)) i j
  else frame m n N (prev m n N (size m n N)) i j

def plan (m n N : Nat) := sheet m n N (schedule m n N)
def circuit (m n N : Nat) : Replay.Dag := (plan m n N).dag (steps m n N)

variable {m n N i j k : Nat} {b : Data m n N} {ds : Rows n N} {u : RowLayout.Table}

private theorem port_depth (hu : ∀ p q, (u p q).depth ≤ 0) (m n N p j : Nat) :
    (port m n N u p j).depth ≤ short m n N + 3 * size m n N + 3 := by
  have h (k : Kind) := kindBit_depth_bound hu m n N p k
  rw [port.eq_def]
  split
  · exact Nat.le_trans (h _) (by unfold short; omega)
  · exact Nat.le_trans (h _) (by unfold short; omega)
  · exact Nat.le_trans (Nat.succ_le_succ (Nat.max_le.mpr ⟨h .bit, h .plane⟩)) (by unfold short; omega)
  · exact address_depth_bound start_law hu _ _ _ _ _

theorem display_depth (hu : ∀ p q, (u p q).depth ≤ 0) (m n N i j : Nat) :
    (display m n N u i j).depth ≤ short m n N + 3 * size m n N + 3 := by
  have hs : short m n N ≤ short m n N + 3 * size m n N + 3 := by omega
  rw [display]
  split
  · exact port_depth hu _ _ _ _ _
  split
  · rw [depth_isolate]; exact Nat.le_trans (paid_depth ..) hs
  split
  · rw [depth_isolate]; exact Nat.le_trans (start_depth ..) hs
  rw [accept, Expr.depth, depth_isolate]
  have := depth_shapeTest m n N
  have := slotsTest_depth_bound hu m n N
  unfold short
  omega

theorem digits_depth (hu : ∀ p q, (u p q).depth ≤ 0) (m n N i j : Nat) :
    (digits m n N u i j).depth ≤ short m n N + 4 * size m n N + 8 := by
  have h : choices n i ≤ 2^(size m n N + 4) := by
    have := (size_bounds m n N).1
    rw [Nat.pow_add, choices]
    split
    · omega
    split <;> omega
  unfold digits
  refine Nat.le_trans (Encoding.depth_anyTree_of_le (d := short m n N + 3 * size m n N + 4)
    h ?_) (by omega)
  exact fun _ _ => Nat.succ_le_succ (Nat.max_le.mpr ⟨display_depth hu .., Nat.zero_le _⟩)

theorem usedBit_depth (m n N q : Nat) : (usedBit m n N q).depth ≤ 11*size m n N + 10 := by
  have : n ≤ 2^size m n N := by have := (size_bounds m n N).1; omega
  unfold usedBit
  refine Nat.le_trans (Encoding.depth_anyTree_of_le (d := 0+(10*size m n N+10)) this ?_) (by omega)
  exact fun _ _ => depth_header _ _ _ (fun _ => Nat.le_refl _)

theorem routed_depth (hu : ∀ p q, (u p q).depth ≤ 0) (m n N q j : Nat) :
    (routed m n N u q j).depth ≤ wide m n N + 1 := by
  rw [routed.eq_def]
  split
  · exact Nat.le_trans (usedBit_depth ..) (by unfold wide; omega)
  · exact Nat.le_trans (depth_relay _ _ _ _ _ (fun _ _ => display_depth hu _ _ _ _ _))
      (by unfold short wide; omega)
  · unfold sourceBit
    refine Nat.le_trans (depth_header (d := 0) _ _ _ ?_) (by unfold wide; omega)
    intro r
    split <;> exact Nat.le_refl _
  · have := display_depth hu m n N q 2
    have := usedBit_depth m n N q
    simp only [Expr.depth, wide]
    unfold short at *
    omega
  · exact Nat.le_trans (depth_relay _ _ _ _ _ (fun _ _ => digits_depth hu _ _ _ _ _))
      (by unfold short wide; omega)

theorem frame_depth (hu : ∀ p q, (u p q).depth ≤ 0) (m n N i j : Nat) :
    (frame m n N u i j).depth ≤ wide m n N + 1 := by
  rw [frame]
  split
  · exact Nat.le_trans (display_depth hu ..) (by unfold short wide; omega)
  split
  · exact Nat.le_trans (digits_depth hu ..) (by unfold short wide; omega)
  · exact routed_depth hu ..

theorem schedule_depth (m n N t i j : Nat) : (schedule m n N t i j).depth ≤ height m n N := by
  rw [schedule, height]
  split
  · exact Nat.le_refl _
  split
  · exact Nat.le.step (seed_depth ..)
  split
  · have hn : 2*n ≤ 2^size m n N := by have := (size_bounds m n N).1; omega
    exact Nat.le_trans (Encoding.depth_anyTree_of_le (d := 1) hn (fun _ _ => Nat.le_refl _))
      (by unfold wide; omega)
  · exact frame_depth (fun _ _ => Nat.le_refl _) _ _ _ _ _

theorem valid (m n N : Nat) : (plan m n N).Valid (steps m n N) :=
  sheet_valid (schedule_depth m n N)

theorem resources (m n N : Nat) :
    let C := circuit m n N
    let L := inputs m n N
    C.inputs = L ∧ C.size = L + cost m n N ∧ C.size ≤ (256*(L+2))^68 ∧
      ∀ i, i < C.size → C.depth i ≤ 1152 * Replay.sizeBits L ^ 2 ∧
        C.gate i = (plan m n N).query i := by
  exact ⟨rfl, rfl, budget_le m n N, fun _ hi =>
    ⟨Nat.le_trans (Layers.all_depth _ (valid m n N) hi) (latency_le m n N),
      Layers.query_eq _ (valid m n N) hi⟩⟩

set_option exponentiation.threshold 640 in
theorem address_space (m n N : Nat) :
    (circuit m n N).size ≤ 2 ^ (612 * Replay.sizeBits (inputs m n N)) :=
  Nat.le_trans (budget_poly m n N) (Replay.polynomial_fit _ _)

def stage (b : Data m n N) (t : Nat) := state b (schedule m n N) t
def panel (b : Data m n N) := stage b (size m n N + 1)
def links (m n N : Nat) := prev m n N (size m n N)
def output (b : Data m n N) (i j : Nat) := (circuit m n N).eval (List.ofFn b.bits) (pin m n N i j)

theorem panel_matches (b : Data m n N) : Matches b (panel b) := state_matches _ _ _

theorem jump_stage (h : Reads b ds) (hl : LinearRows ds) (hk : k ≤ size m n N) :
    RowLayout.Hot (2*n) (stage b (k+1)) (prev m n N k) (RowLayout.jump k (hop (List.ofFn ds))) := by
  induction k with
  | zero =>
    intro p hp q hq
    have hn : n ≠ 0 := by omega
    rw [stage, state_get _ _ _ (by unfold bands; omega) (by unfold pitch; omega)]
    simp only [schedule, ite_eq_right hn, ite_true]
    exact seed_eval (state_matches b _ 0) h _ hp _ hq
  | succ k ih =>
    have hh := RowLayout.compose_hot (RowLayout.closed_jump (hop_closed hl) k) (ih (by omega))
    intro p hp q hq
    have hn : n ≠ 0 := by omega
    rw [stage, state_get _ _ _ (by unfold bands; omega) (by unfold pitch; omega)]
    simp only [schedule, ite_eq_right hn, Nat.succ_ne_zero, ite_false, ite_eq_left hk,
      Nat.add_sub_cancel]
    exact hh _ hp _ hq

theorem links_hot (h : Reads b ds) (hl : LinearRows ds) :
    RowLayout.Hot (2*n) (panel b) (links m n N) (RowLayout.jump (size m n N) (hop (List.ofFn ds))) :=
  jump_stage h hl (Nat.le_refl _)

theorem pin_lt (m N : Nat) (hi : i < bands n) (hj : j < pitch n) :
    pin m n N i j < (circuit m n N).size :=
  (pin_correct (valid m n N) ⟨fun _ => false⟩ hi hj).1

theorem output_frame (b : Data m n N) (hn : n ≠ 0) (hi : i < bands n) (hj : j < pitch n) :
    output b i j = (frame m n N (links m n N) i j).eval (panel b) := by
  rw [output, circuit, plan, (pin_correct (valid m n N) b hi hj).2]
  simp only [rounds, ite_eq_right hn, schedule, Nat.succ_ne_zero, ite_false, Nat.not_succ_le_self]
  rfl

theorem output_pos (b : Data m n N) (hn : n ≠ 0) (hi : i < 4*n+3) (hj : j < pitch n) :
    output b i j = (display m n N (links m n N) i j).eval (panel b) := by
  rw [output_frame b hn (by unfold bands; omega) hj, frame, ite_eq_left hi]

theorem output_zero (b : Data m 0 N) (hi : i < bands 0) (hj : j < pitch 0) :
    output b i j = (if i = 2 then decide (3 ≤ N) else decide (i < 2 ∧ j = 0)) := by
  rw [output, circuit, plan, (pin_correct (valid m 0 N) b hi hj).2]
  simp only [schedule, ite_true, Expr.eval]

#print axioms valid
#print axioms resources
#print axioms address_space
#print axioms jump_stage
#print axioms links_hot
#print axioms output_pos
#print axioms output_zero

end CCV.MixedInput
