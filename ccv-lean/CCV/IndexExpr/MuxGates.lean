import CCV.IndexExpr.Value
import CCV.Sharing.Address

namespace CCV.IndexExpr.Mux
open Replay Sharing SeriesDag SeriesDag.Encoded RowLayout

variable {w n m cap p j i : Nat}

def startAt (w n m cap : Nat) :=
  inputs w n m + RowLayout.cost w n m + Dynamic.runN (11*n) (BooleanValue.rounds (min n cap))

def span (n : Nat) := muxN (11*n)
def gateNo (w n m cap p j : Nat) := startAt w n m cap + p * span n + j

theorem size (w n m cap : Nat) : (graph w n m cap).size = startAt w n m cap + 2*n * span n := by
  rw [(graph_size w n m cap).2, (size_exact w n m cap).2, finishN, ← Nat.add_assoc]
  rfl

theorem value_gateNo (w n m cap p : Nat) :
    Encoded.valuePin w n m cap p = gateNo w n m cap p (span n-1) := rfl

private theorem input_of_build {α β : Type} {M : Nat} (a : Build α) (b : Build β) (hi : i < M) :
    (compile (fromInputs M a) b).gate i = .inp i := by
  have h : i < (fromInputs M a).size := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
  exact (extend_gate_old (fromInputs M a) _ h).trans (extend_gate_old (inputsDag M) _ hi)

theorem input_gate (cap : Nat) (hi : i < inputs w n m) : (graph w n m cap).gate i = .inp i := by
  have he : i < inputs (field w n) n m := by rwa [field_inputs]
  exact input_of_build ((plan (field w n) n m cap).build id (steps (field w n) n m))
    (suffixB w n m cap) he

private theorem lane {D : Dag} {a : Build Bus} {src : Nat → Bus} {M N k : Nat}
    (hb : Mantissa.Built D (seqB a (fun data =>
      parB k (muxN M) (fun i => muxB M (src i) data))) (N + k * muxN M))
    (hp : p < k) (hj : j < muxN M) :
    (compile D (seqB a (fun data => parB k (muxN M) (fun i => muxB M (src i) data)))).gate
        (D.size + N + p * muxN M + j) =
      (muxB M (src p) (a D.size).out (D.size + N + p * muxN M)).gate j := by
  have ha : (a D.size).size = N := Nat.add_right_cancel (Nat.add_left_cancel
    (show D.size + ((a D.size).size + k * muxN M) = D.size + (N + k * muxN M) from hb.size))
  have hr := hb.gate (N + (p*muxN M + j)) (Nat.add_lt_add_left (lane_bound hp hj) _)
  rw [← Nat.add_assoc D.size N, ← Nat.add_assoc] at hr
  apply hr.trans
  obtain ⟨q, r⟩ := lane_unpack p hj
  simp only [seqB, ha, ite_eq_right (show ¬ N + (p*muxN M + j) < N by omega),
    Nat.add_sub_cancel_left, parB, q, r]

theorem block_gate (w m cap : Nat) (hp : p < 2*n) (hj : j < span n) :
    ∃ data, (graph w n m cap).gate (gateNo w n m cap p j) =
      (muxB (11*n) (portBus n (terminal w n m) p) data (startAt w n m cap + p*span n)).gate j := by
  let h := BooleanValue.rounds (min n cap)
  let a := Dynamic.runB (11*n) h (pins n (terminal w n m))
  let D := circuit w n m cap
  refine ⟨(a D.size).out, ?_⟩
  have hx := lane (D := D) (a := a) (src := portBus n (terminal w n m)) (M := 11*n)
    (N := Dynamic.runN (11*n) h) (graph_built w n m cap).1 hp hj
  have hd : D.size = inputs w n m + RowLayout.cost w n m := (size_exact w n m cap).2
  rw [hd] at hx
  rw [hd]
  exact hx

/-- Local numbers in the left padded block and the last node. -/
def Outer (S j : Nat) := j < S/2 ∨ j = S-1

def answer (S src i j : Nat) : Gate :=
  if j < S/2 then
    if j < S/2 - 1 then .lit false else .bin .and src src
  else .bin .and (i - S/2 - 1) (i - 1)

private theorem slot_outer {h : Nat} (src : Bus) (e : Words.Expr) (b : Nat)
    (ho : Outer (slots (h+1)) j) :
    slot src (h+1) (.and (.var 0) e) b j = answer (slots (h+1)) (src 0) (b+j) j := by
  have hs := slots_step h
  have hp := slots_pos h
  have half : slots (h+1)/2 = slots h := by omega
  rw [answer, half, slot, nodeGate]
  rcases ho with hl | hr
  · have hj : j < slots h := by omega
    rw [ite_eq_left hj, ite_eq_left hj, slot, padGate]
    by_cases he : j = slots h - 1
    · rw [ite_eq_left he, ite_eq_right (by omega)]
    · rw [ite_eq_right he, ite_eq_left (by omega)]
  · have h1 : ¬ j < slots h := by omega
    have h2 : ¬ j < slots h + slots h := by omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, root, root]
    congr 1 <;> omega

private theorem mux_outer (M b : Nat) (addr data : Bus) (ho : Outer (muxN M) j) :
    (muxB M addr data b).gate j = answer (muxN M) (addr 0) (b+j) j := by
  have hh : 0 < muxHeight M := by unfold muxHeight; omega
  have e : muxWire M addr data 0 = addr 0 := by simp [muxWire]
  rw [← e]
  unfold muxB muxN muxExpr at *
  cases hx : muxHeight M with
  | zero => omega
  | succ h =>
    rw [hx] at ho
    exact slot_outer _ _ _ ho

theorem outer_gate (w m cap : Nat) (hp : p < 2*n) (hj : j < span n) (ho : Outer (span n) j) :
    (graph w n m cap).gate (gateNo w n m cap p j) =
      answer (span n) (present w n m p) (gateNo w n m cap p j) j := by
  obtain ⟨data, he⟩ := block_gate w m cap hp hj
  exact he.trans (mux_outer _ _ _ data ho)

#print axioms input_gate
#print axioms block_gate
#print axioms outer_gate

end CCV.IndexExpr.Mux
