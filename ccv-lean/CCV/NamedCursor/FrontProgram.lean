import CCV.NamedCursor.FrontLanes

namespace CCV.NamedCursor.Front
open Registers Replay Sharing IndexExpr TreeCursor NamedGraph
open CCV.IndexExpr.Shape (dim)
open CCV.MuxCursor (Code)
open CCV.MuxCursor.Plan (closed)

theorem size (m w n s : Nat) :
    (front m w n s).size = tape m w n + lanes m w n * slots (height m w n) := by
  rw [front, Encoding.Circuit.dag_size, bus, List.length_ofFn]

theorem input_gate {m w n i : Nat} (s : Nat) (hi : i < tape m w n) :
    (front m w n s).gate i = .inp i :=
  extend_gate_old (inputsDag (tape m w n))
    (Encoding.Circuit.build (tape m w n) (height m w n) (bus m w n s) (tape m w n)) hi

theorem slot_gate {m w n p j : Nat} (s : Nat) (hp : p < lanes m w n) (hj : j < slots (height m w n)) :
    let b := tape m w n + p * slots (height m w n)
    (front m w n s).gate (b+j) =
      slot id (height m w n) (Encoding.Circuit.clip (tape m w n) (signal m w n s p)) b j := by
  let a := tape m w n
  let h := height m w n
  let t := Encoding.Circuit.build a h (bus m w n s) a
  have hd (e : Words.Expr) (he : e ∈ bus m w n s) : e.depth ≤ h := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact signal_depth ..
  have hs : Safe a t := (Encoding.Circuit.build_spec hd a []).1
  have hsize : p * slots h + j < t.size := by
    change p * slots h + j < (bus m w n s).length * slots h
    rw [bus, List.length_ofFn]
    exact lane_bound hp hj
  have lookup : (bus m w n s)[p]? = some (signal m w n s p) := by simp [bus, hp]
  have ht := (extend_exact_iff (inputsDag a) t).mpr hs _ hsize
  change (front m w n s).gate (a + (p * slots h + j)) =
    slot id h (Encoding.Circuit.bus a (bus m w n s) ((p * slots h + j)/slots h))
      (a + ((p * slots h + j)/slots h)*slots h) ((p * slots h + j)%slots h) at ht
  rw [← Nat.add_assoc, (lane_unpack p hj).1, (lane_unpack p hj).2, Encoding.Circuit.bus, lookup] at ht
  exact ht

private theorem test_iff (m w n : Expr 1) (z i : Nat) :
    0 < (owns m w n).eval z (arg i) ↔
      band (m.eval z (arg i)) (w.eval z (arg i)) (n.eval z (arg i)) i := by
  let x := arg i
  let M := m.eval z x
  let W := w.eval z x
  let N := n.eval z x
  let a := tape M W N
  let u := slots (height M W N)
  let c := Roots.depthSlots m w n
  let d := Expr.idNo - Roots.lengthCode m w n
  let p := d/c
  let j := d%c
  have hc : c.eval z x = u := Roots.eval_slots m w n z x
  have hp : p.eval z x = (i-a)/u := congrArg ((i-a) / ·) hc
  have hj : j.eval z x = (i-a)%u := congrArg ((i-a) % ·) hc
  change 0 < (if i < a then 1 else if p.eval z x < lanes M W N then
    ((Piece.lane m w n p).owns c j).eval z x else 0) ↔ i < a ∨
      ((i-a)/u < lanes M W N ∧ (Region.lane M W N ((i-a)/u)).Contains u ((i-a)%u))
  by_cases hi : i < a
  · rw [ite_eq_left hi]
    exact iff_of_true Nat.zero_lt_one (.inl hi)
  rw [ite_eq_right hi, or_iff_right hi, hp]
  by_cases hl : (i-a)/u < lanes M W N
  · rw [ite_eq_left hl, and_iff_right hl]
    have h := (Piece.tracks_lane (z := z) (x := x) m w n p 0 (by rw [hp]; exact hl)).domain c j
    rwa [hp, hj, hc] at h
  simp [hl]

private theorem answer (m w n : Expr 1) (s z i : Nat)
    (hk : band (m.eval z (arg i)) (w.eval z (arg i)) (n.eval z (arg i)) i) :
    (gate m w n).eval z (arg i) =
      (front (m.eval z (arg i)) (w.eval z (arg i)) (n.eval z (arg i)) s).gate i := by
  let x := arg i
  let M := m.eval z x
  let W := w.eval z x
  let N := n.eval z x
  let a := tape M W N
  let u := slots (height M W N)
  let c := Roots.depthSlots m w n
  let d := Expr.idNo - Roots.lengthCode m w n
  let p := d/c
  let j := d%c
  let b := Roots.lengthCode m w n + p*c
  have hc : c.eval z x = u := Roots.eval_slots m w n z x
  have hp : p.eval z x = (i-a)/u := congrArg ((i-a) / ·) hc
  have hj : j.eval z x = (i-a)%u := congrArg ((i-a) % ·) hc
  have eb : b.eval z x = a + (i-a)/u*u := by
    change a + p.eval z x*c.eval z x = _
    rw [hp, hc]
  change (if i < a then Gate.inp i else ((Piece.lane m w n p).run c b j).eval z x) = _
  by_cases hi : i < a
  · rw [ite_eq_left hi, input_gate s hi]
  rw [ite_eq_right hi]
  obtain ⟨hl, hg⟩ := Or.resolve_left hk hi
  have h := Piece.tracks_lane (z := z) (x := x) m w n p s (by rw [hp]; exact hl)
  have out := h.gate c b j hc (by rw [hp, hj]; exact hg)
  rw [eb, hp, hj] at out
  have hslot := slot_gate (m := M) (w := W) (n := N) s hl (Nat.mod_lt (i-a) (slots_pos (height M W N)))
  have addr : a + (i-a)/u*u + (i-a)%u = i := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.div_add_mod, Nat.add_sub_of_le (Nat.le_of_not_lt hi)]
  dsimp only at hslot
  rw [addr] at hslot
  exact out.trans hslot.symm

private theorem eval_dim (e : Expr 0) (z i : Nat) :
    (closed e).eval z (arg i) = dim e z := MuxCursor.Plan.eval_closed ..

theorem owns_iff (m w n s : Expr 0) (z i : Nat) :
    0 < (owns (closed m) (closed w) (closed n)).eval z (arg i) ↔ Known m w n s z i := by
  rw [test_iff, eval_dim, eval_dim, eval_dim, Known]

variable {m w n s : Expr 0} {r z i : Nat}

theorem Known.eval (h : Known m w n s z i) :
    (gate (closed m) (closed w) (closed n)).eval z (arg i) =
      (front (dim m z) (dim w z) (dim n z) (dim s z)).gate i := by
  have he := answer (closed m) (closed w) (closed n) (dim s z) z i
  rw [eval_dim, eval_dim, eval_dim] at he
  exact he h

theorem Known.lt (h : Known m w n s z i) :
    i < (front (dim m z) (dim w z) (dim n z) (dim s z)).size := by
  rw [size]
  let a := tape (dim m z) (dim w z) (dim n z)
  let k := lanes (dim m z) (dim w z) (dim n z)
  let u := slots (height (dim m z) (dim w z) (dim n z))
  change i < a + k*u
  rcases h with h | ⟨hp, _⟩
  · exact Nat.lt_of_lt_of_le h (Nat.le_add_right ..)
  · have hi : i-a < k*u := (Nat.div_lt_iff_lt_mul (slots_pos _)).mp hp
    omega

theorem Known.spec (h : Known m w n s z i) (rest : Code) (hb : i < (z+2)^r) :
    (program m w n s r rest).Spec z i
      ((front (dim m z) (dim w z) (dim n z) (dim s z)).gate i) := by
  unfold program
  apply Code.select_spec
  rw [ite_eq_left ((owns_iff ..).mpr h), ← h.eval]
  exact Code.patch_spec (Patch.straight_matches ..) hb

theorem outside {rest : Code} {g : Gate} (h : ¬ Known m w n s z i) (hr : rest.Spec z i g) :
    (program m w n s r rest).Spec z i g := by
  unfold program
  apply Code.select_spec
  rw [ite_eq_right (mt (owns_iff m w n s z i).mp h)]
  exact hr

set_option linter.unusedVariables false in
theorem spec (rest : Code)
    (hi : i < (front (dim m z) (dim w z) (dim n z) (dim s z)).size)
    (hb : i < (z+2)^r)
    (hr : ¬ Known m w n s z i → rest.Spec z i
      ((front (dim m z) (dim w z) (dim n z) (dim s z)).gate i)) :
    (program m w n s r rest).Spec z i
      ((front (dim m z) (dim w z) (dim n z) (dim s z)).gate i) := by
  by_cases h : Known m w n s z i
  · exact h.spec rest hb
  exact outside h (hr h)

#print axioms slot_gate
#print axioms owns_iff
#print axioms Known.eval
#print axioms Known.spec
#print axioms outside
#print axioms spec

end CCV.NamedCursor.Front
