import CCV.NamedCursor.FrontProgram

namespace CCV.NamedCursor.Front
open Registers Replay Sharing IndexExpr NamedGraph
open CCV.IndexExpr.Shape (dim)
open CCV.MuxCursor (Code)

namespace Region

/-- Both child roots of a non-leaf fit in this region. -/
def Paired : Region → Prop
  | .hole => False
  | .all => True
  | .fork a b => a ≠ .hole ∧ b ≠ .hole

theorem fold_nonempty {a : Region} (ha : a ≠ hole) (t n : Nat) : fold a t n ≠ hole := by
  cases t <;> rw [fold] <;> split
  all_goals first | intro h; cases h | split <;> first | exact ha | intro h; cases h

theorem paired (m w n p : Nat) : (lane m w n p).Paired := by
  unfold lane
  split
  · exact ⟨by simp, fold_nonempty (a := emit) (by simp [emit]) _ _⟩
  split
  · trivial
  split
  · simp [flag, Paired, cmp]
  have h : 2 ≤ bits m w n := Nat.succ_le_succ (Nat.succ_pos _)
  rw [fold, ite_eq_right (by omega), ite_eq_right (by omega)]
  exact ⟨fold_nonempty (a := check) (by simp [check]) _ _,
    fold_nonempty (a := check) (by simp [check]) _ _⟩

theorem children {a : Region} (ha : a.Paired) (h : Nat) :
    a.Contains (slots (h+1)) (slots h-1) ∧
    a.Contains (slots (h+1)) (slots h+(slots h-1)) := by
  cases a with
  | hole => exact False.elim ha
  | all => exact ⟨True.intro, True.intro⟩
  | fork l r =>
    have pos := slots_pos h
    have half : slots (h+1) / 2 = slots h := by rw [slots_step]; omega
    rw [Contains, Contains, half, ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel_left]
    exact ⟨root ha.1 h, root ha.2 h⟩

end Region

def base (m w n p : Nat) := tape m w n + p * slots (height m w n)

theorem band_at {m w n p j : Nat} (hj : j < slots (height m w n)) :
    band m w n (base m w n p + j) ↔
      p < lanes m w n ∧ (Region.lane m w n p).Contains (slots (height m w n)) j := by
  have lo : ¬ base m w n p + j < tape m w n := by unfold base; omega
  unfold band
  rw [or_iff_right lo, base, Nat.add_assoc, Nat.add_sub_cancel_left,
    (lane_unpack p hj).1, (lane_unpack p hj).2]

variable {m w n s : Expr 0} {z i p j r : Nat}

theorem input_known (hi : i < tape (dim m z) (dim w z) (dim n z)) : Known m w n s z i := .inl hi

theorem slot_known (hp : p < lanes (dim m z) (dim w z) (dim n z))
    (hj : j < slots (height (dim m z) (dim w z) (dim n z)))
    (hg : (Region.lane (dim m z) (dim w z) (dim n z) p).Contains
      (slots (height (dim m z) (dim w z) (dim n z))) j) :
    Known m w n s z (base (dim m z) (dim w z) (dim n z) p + j) :=
  (band_at hj).mpr ⟨hp, hg⟩

theorem ext_known (hp : length (dim m z) (dim w z) (dim n z) ≤ p)
    (hd : p < dataLen (dim m z) (dim w z) (dim n z))
    (hj : j < slots (height (dim m z) (dim w z) (dim n z))) :
    Known m w n s z (base (dim m z) (dim w z) (dim n z) p + j) := by
  apply slot_known (by unfold lanes; omega) hj
  rw [Region.lane, ite_eq_right (Nat.not_lt.mpr hp), ite_eq_left hd]
  trivial

theorem source_known (hp : p < length (dim m z) (dim w z) (dim n z))
    (hj : j < slots (height (dim m z) (dim w z) (dim n z)) / 2) :
    Known m w n s z (base (dim m z) (dim w z) (dim n z) p + j) := by
  apply slot_known (by unfold lanes dataLen; omega) (by omega)
  rw [Region.lane, ite_eq_left hp, Region.Contains, ite_eq_left hj]
  trivial

theorem pin_known (hp : p < lanes (dim m z) (dim w z) (dim n z)) :
    Known m w n s z (pin (dim m z) (dim w z) (dim n z) p) := by
  let h := height (dim m z) (dim w z) (dim n z)
  refine slot_known hp (j := slots h - 1) ?_ (Region.root ?_ h)
  · change slots h - 1 < slots h
    have := slots_pos h
    omega
  have t := Region.paired (dim m z) (dim w z) (dim n z) p
  intro e
  rw [e] at t
  exact t

private theorem preds {h a b l u : Nat} {e : Words.Expr} {op : Op} {P : Nat → Prop}
    (hi : ∀ i, i < a → P i) (hl : P (root b h)) (hr : P (root (b+slots h) h))
    (hg : slot id (h+1) (Encoding.Circuit.clip a e) b (slots (h+1)-1) = .bin op l u) : P l ∧ P u := by
  have last : slots (h+1)-1 = slots h + slots h := by rw [slots_step]; omega
  have ge : ¬ slots h + slots h < slots h := by omega
  cases e with
  | lit => rw [Encoding.Circuit.clip, slot, padGate, ite_eq_left rfl] at hg; cases hg
  | var i =>
    rw [Encoding.Circuit.clip] at hg
    split at hg
    · rename_i hlt
      rw [slot, padGate, ite_eq_left rfl] at hg
      cases hg
      exact ⟨hi i hlt, hi i hlt⟩
    · rw [slot, padGate, ite_eq_left rfl] at hg; cases hg
  | and _ _ | or _ _ | xor _ _ | not _ =>
    rw [Encoding.Circuit.clip, slot, nodeGate, last, ite_eq_right ge, ite_eq_right (Nat.lt_irrefl _)] at hg
    cases hg
    exact ⟨hl, hr⟩

theorem parents_known {l u : Nat} {op : Op} (hp : p < lanes (dim m z) (dim w z) (dim n z))
    (hg : (front (dim m z) (dim w z) (dim n z) (dim s z)).gate
      (pin (dim m z) (dim w z) (dim n z) p) = .bin op l u) :
    Known m w n s z l ∧ Known m w n s z u := by
  let M := dim m z
  let W := dim w z
  let N := dim n z
  let h := 17 * Encoding.Extra.Named.size M W N + 17
  have pos := slots_pos h
  have count := slots_step h
  have hj : slots (h+1) - 1 < slots (height M W N) := by
    change slots (h+1)-1 < slots (h+1)
    omega
  have eq := slot_gate (dim s z) hp hj
  have gate := eq.symm.trans hg
  obtain ⟨hl, hr⟩ := Region.children (Region.paired M W N p) h
  apply preds (h := h) (P := Known m w n s z) (b := base M W N p)
    (fun _ hi => input_known hi) _ _ gate
  · exact slot_known hp (j := slots h-1) (by change slots h-1 < slots (h+1); omega) hl
  · rw [root, Nat.add_assoc]
    exact slot_known hp (j := slots h+(slots h-1))
      (by change slots h+(slots h-1) < slots (h+1); omega) hr

/-- No fallback hypothesis for a root query or either of its actual predecessors. -/
theorem one_hop (rest : Code) {l u : Nat} {op : Op}
    (hp : p < lanes (dim m z) (dim w z) (dim n z))
    (hb : (front (dim m z) (dim w z) (dim n z) (dim s z)).size ≤ (z+2)^r)
    (hg : (front (dim m z) (dim w z) (dim n z) (dim s z)).gate
      (pin (dim m z) (dim w z) (dim n z) p) = .bin op l u) :
    let a := program m w n s r rest
    let d := front (dim m z) (dim w z) (dim n z) (dim s z)
    let ask := fun j => GateRuns a.gen (parameter z) (a.width z) (a.space z) j (d.gate j)
    ask (pin (dim m z) (dim w z) (dim n z) p) ∧ ask l ∧ ask u := by
  intro a d ask
  have go {j : Nat} (h : Known m w n s z j) : ask j := (h.spec rest (Nat.lt_of_lt_of_le h.lt hb)).runs
  obtain ⟨hl, hr⟩ := parents_known hp hg
  exact ⟨go (pin_known hp), go hl, go hr⟩

#print axioms input_known
#print axioms ext_known
#print axioms source_known
#print axioms pin_known
#print axioms parents_known
#print axioms one_hop

end CCV.NamedCursor.Front
