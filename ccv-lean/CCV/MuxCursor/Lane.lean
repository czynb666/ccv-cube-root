import CCV.IndexExpr.MuxGates

namespace CCV.MuxCursor.Lane
open Replay Sharing SeriesDag SeriesDag.Encoded RowLayout IndexExpr

variable {w n m cap i p j : Nat}

/-- The output bus of the bank immediately before the parallel muxes. -/
def data (w n m cap : Nat) : Bus :=
  (Dynamic.runB (11*n) (BooleanValue.rounds (min n cap)) (pins n (terminal w n m))
    (inputs w n m + RowLayout.cost w n m)).out

theorem bounds (w m cap : Nat) (hp : p < 2*n) (hj : j < Mux.span n) :
    Mux.startAt w n m cap ≤ Mux.gateNo w n m cap p j ∧
    Mux.gateNo w n m cap p j < (graph w n m cap).size := by
  rw [Mux.size, Mux.gateNo, Nat.add_assoc]
  exact ⟨Nat.le_add_right .., Nat.add_lt_add_left (lane_bound hp hj) _⟩

theorem div_mod (w m cap p : Nat) (hj : j < Mux.span n) :
    let r := Mux.gateNo w n m cap p j - Mux.startAt w n m cap
    r / Mux.span n = p ∧ r % Mux.span n = j := by
  rw [Mux.gateNo, Nat.add_assoc, Nat.add_sub_cancel_left]
  exact lane_unpack p hj

theorem unpack (hl : Mux.startAt w n m cap ≤ i) (hi : i < (graph w n m cap).size) :
    let r := i - Mux.startAt w n m cap
    r / Mux.span n < 2*n ∧ r % Mux.span n < Mux.span n ∧
      i = Mux.gateNo w n m cap (r / Mux.span n) (r % Mux.span n) := by
  have hs : 0 < Mux.span n := slots_pos _
  rw [Mux.size] at hi
  have hr : i - Mux.startAt w n m cap < 2*n * Mux.span n := by omega
  refine ⟨(Nat.div_lt_iff_lt_mul hs).mpr hr, Nat.mod_lt _ hs, ?_⟩
  rw [Mux.gateNo, Nat.add_assoc, Nat.mul_comm, Nat.div_add_mod, Nat.add_sub_of_le hl]

theorem range_iff (w n m cap i : Nat) :
    Mux.startAt w n m cap ≤ i ∧ i < (graph w n m cap).size ↔
      ∃ p j, p < 2*n ∧ j < Mux.span n ∧ i = Mux.gateNo w n m cap p j := by
  constructor
  · rintro ⟨hl, hi⟩
    obtain ⟨hp, hj, he⟩ := unpack hl hi
    exact ⟨_, _, hp, hj, he⟩
  · rintro ⟨p, j, hp, hj, rfl⟩
    exact bounds w m cap hp hj

private theorem after_bank {D : Dag} {a : Build Bus} {f : Bus → Nat → Build Nat} {k S N : Nat}
    (hb : Mantissa.Built D (seqB a (fun r => parB k S (f r))) (N + k*S)) :
    (a D.size).size = N ∧ ∀ q, q < k*S →
      (compile D (seqB a (fun r => parB k S (f r)))).gate (D.size + N + q) =
        (parB k S (f (a D.size).out) (D.size + N)).gate q := by
  have ha : (a D.size).size = N := Nat.add_right_cancel (Nat.add_left_cancel
    (show D.size + ((a D.size).size + k*S) = D.size + (N + k*S) from hb.size))
  refine ⟨ha, fun q hq => ?_⟩
  rw [Nat.add_assoc, hb.gate _ (Nat.add_lt_add_left hq N)]
  simp only [seqB, ha, ite_eq_right (show ¬ N + q < N by omega), Nat.add_sub_cancel_left]

private theorem tail_spec (w n m cap : Nat) :
    let C := circuit w n m cap
    let a := Dynamic.runB (11*n) (BooleanValue.rounds (min n cap)) (pins n (terminal w n m))
    let tailB := fun r => parB (2*n) (Mux.span n) (fun p => muxB (11*n) (portBus n (terminal w n m) p) r)
    C.size + (a C.size).size = Mux.startAt w n m cap ∧
      ∀ q, q < 2*n * Mux.span n → (graph w n m cap).gate (Mux.startAt w n m cap + q) =
        (tailB (data w n m cap) (Mux.startAt w n m cap)).gate q := by
  intro C a tailB
  obtain ⟨ha, hg⟩ := after_bank (D := C) (a := a) (k := 2*n) (S := Mux.span n)
    (f := fun r p => muxB (11*n) (portBus n (terminal w n m) p) r)
    (N := Dynamic.runN (11*n) (BooleanValue.rounds (min n cap))) (graph_built w n m cap).1
  have hc : C.size = inputs w n m + RowLayout.cost w n m := (size_exact w n m cap).2
  rw [hc] at hg
  exact ⟨by rw [ha, hc]; rfl, hg⟩

theorem block_gate (w m cap : Nat) (hp : p < 2*n) (hj : j < Mux.span n) :
    (graph w n m cap).gate (Mux.gateNo w n m cap p j) =
      (muxB (11*n) (portBus n (terminal w n m) p) (data w n m cap)
        (Mux.startAt w n m cap + p * Mux.span n)).gate j := by
  rw [Mux.gateNo, Nat.add_assoc, (tail_spec w n m cap).2 _ (lane_bound hp hj)]
  obtain ⟨hd, hm⟩ := lane_unpack p hj
  simp only [parB, hd, hm]

theorem gate (hl : Mux.startAt w n m cap ≤ i) (hi : i < (graph w n m cap).size) :
    let r := i - Mux.startAt w n m cap
    let p := r / Mux.span n
    (graph w n m cap).gate i =
      (muxB (11*n) (portBus n (terminal w n m) p) (data w n m cap)
        (Mux.startAt w n m cap + p * Mux.span n)).gate (r % Mux.span n) := by
  obtain ⟨hp, hj, he⟩ := unpack hl hi
  exact (congrArg (graph w n m cap).gate he).trans (block_gate w m cap hp hj)

/-- The actual last pack of `Encoded.realizes_iff`, with its original base and bus. -/
theorem packRuns_iff (w n m cap W space : Nat) (g : Gen) (params : List Bool) :
    let C := circuit w n m cap
    let a := Dynamic.runB (11*n) (BooleanValue.rounds (min n cap)) (pins n (terminal w n m))
    let tailB := fun r => parB (2*n) (Mux.span n) (fun p => muxB (11*n) (portBus n (terminal w n m) p) r)
    PackRuns g params W space (C.size+(a C.size).size) (tailB (a C.size).out (C.size+(a C.size).size)) ↔
      ∀ i, Mux.startAt w n m cap ≤ i → i < (graph w n m cap).size →
        GateRuns g params W space i ((graph w n m cap).gate i) := by
  intro C a tailB
  obtain ⟨hb, hg⟩ := tail_spec w n m cap
  have hd : (a C.size).out = data w n m cap := by
    rw [show C.size = inputs w n m + RowLayout.cost w n m from (size_exact w n m cap).2]
    rfl
  rw [hb, hd]
  constructor
  · intro runs i hl hi
    rw [Mux.size] at hi
    have hq : i - Mux.startAt w n m cap < 2*n * Mux.span n := by omega
    have h := runs _ hq
    rw [← hg _ hq, Nat.add_sub_of_le hl] at h
    exact h
  · intro runs q hq
    rw [← hg q hq]
    exact runs _ (Nat.le_add_right ..) (by rw [Mux.size]; exact Nat.add_lt_add_left hq _)

theorem packRuns {g : Gen} {params : List Bool} {W space : Nat}
    (runs : ∀ i, Mux.startAt w n m cap ≤ i → i < (graph w n m cap).size →
      GateRuns g params W space i ((graph w n m cap).gate i)) :
    let C := circuit w n m cap
    let a := Dynamic.runB (11*n) (BooleanValue.rounds (min n cap)) (pins n (terminal w n m))
    let tailB := fun r => parB (2*n) (muxN (11*n)) (fun p => muxB (11*n) (portBus n (terminal w n m) p) r)
    PackRuns g params W space (C.size+(a C.size).size) (tailB (a C.size).out (C.size+(a C.size).size)) :=
  (packRuns_iff w n m cap W space g params).mpr runs

theorem realizes_iff (w n m cap W space : Nat) (g : Gen) (params : List Bool) :
    let C := circuit w n m cap
    let a := Dynamic.runB (11*n) (BooleanValue.rounds (min n cap)) (pins n (terminal w n m))
    g.Realizes params (graph w n m cap) W space ↔ g.Realizes params C W space ∧
      PackRuns g params W space C.size (a C.size) ∧
      ∀ i, Mux.startAt w n m cap ≤ i → i < (graph w n m cap).size →
        GateRuns g params W space i ((graph w n m cap).gate i) := by
  intro C a
  exact (Encoded.realizes_iff w n m cap W space g params).trans
    (and_congr_right fun _ => and_congr_right fun _ => packRuns_iff w n m cap W space g params)

#print axioms bounds
#print axioms div_mod
#print axioms unpack
#print axioms range_iff
#print axioms block_gate
#print axioms gate
#print axioms packRuns_iff
#print axioms packRuns
#print axioms realizes_iff

end CCV.MuxCursor.Lane
