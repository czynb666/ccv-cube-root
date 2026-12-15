import CCV.IndexExpr.RowsShape

namespace CCV.TreeCursor.Sheet
open Registers Replay Sharing IndexExpr

/-- The seed repeats the input bits. At zero input length `sheet` clips
    every seed reference to false. All later layers square the relation. -/
def body (w n m t : Nat) : RowLayout.Table :=
  if t = 0 then fun p q => .var (RowLayout.index n p q % RowLayout.inputs w n m)
  else RowLayout.compose (2*n) (RowLayout.prev w n m (t-1))

def layout (w n m : Nat) := RowLayout.sheet w n m (body w n m)

def dag (w n m : Nat) := (layout w n m).dag (RowLayout.steps w n m)

theorem valid (w n m : Nat) : (layout w n m).Valid (RowLayout.steps w n m) := by
  apply RowLayout.sheet_valid
  intro t p q
  unfold body
  split
  · exact Nat.zero_le _
  · exact RowLayout.compose_depth _ _ _ _ _ _

theorem inputs (w n m : Nat) : (dag w n m).inputs = RowLayout.inputs w n m := rfl

theorem size (w n m : Nat) :
    (dag w n m).size = RowLayout.inputs w n m + RowLayout.gates w n m := rfl

section Gates
variable {w n m i t u j : Nat}

theorem input_gate (hi : i < RowLayout.inputs w n m) : (dag w n m).gate i = .inp i := by
  have h : i < (dag w n m).size := by rw [size]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
  exact ((layout w n m).query_eq (valid w n m) h).trans (ite_eq_left hi)

theorem gate_at (ht : t < RowLayout.steps w n m) (hu : u < RowLayout.columns n)
    (hj : j < slots (RowLayout.wide w n m)) :
    (dag w n m).gate ((layout w n m).base t u + j) =
      slot ((layout w n m).wire (RowLayout.inputs w n m) id) (RowLayout.wide w n m)
        (Encoding.Circuit.clip (RowLayout.offset w n m t)
          (body w n m t (u / RowLayout.pitch n) (u % RowLayout.pitch n)))
        ((layout w n m).base t u) j :=
  (layout w n m).gate_at (valid w n m) ht hu hj

theorem seed_gate (hu : u < RowLayout.columns n) (hj : j < slots (RowLayout.wide w n m)) :
    (dag w n m).gate ((layout w n m).base 0 u + j) =
      slot ((layout w n m).wire (RowLayout.inputs w n m) id) (RowLayout.wide w n m)
        (Encoding.Circuit.clip (RowLayout.inputs w n m) (.var (u % RowLayout.inputs w n m)))
        ((layout w n m).base 0 u) j := by
  rw [gate_at (by unfold RowLayout.steps; omega) hu hj, body, ite_eq_left rfl, RowLayout.index,
    Nat.mul_comm (u / RowLayout.pitch n), Nat.div_add_mod, RowLayout.offset, Nat.zero_mul,
    Nat.add_zero]

/-- This is equality of physical gate descriptors, including padding and
    predecessor numbers. The two DAGs need not agree on the seed values. -/
theorem middle (cap : Nat) (ht : 0 < t) (hh : t ≤ Encoding.height w n m)
    (hu : u < RowLayout.columns n) (hj : j < slots (RowLayout.wide w n m)) :
    (dag w n m).gate ((layout w n m).base t u + j) =
      (RowLayout.dag w n m cap).gate ((layout w n m).base t u + j) := by
  have h : t < RowLayout.steps w n m := by unfold RowLayout.steps; omega
  have he : body w n m t = RowLayout.schedule w n m cap t := by
    cases t with
    | zero => omega
    | succ k =>
      rw [body, ite_eq_right (Nat.succ_ne_zero k), RowLayout.schedule]
      exact (ite_eq_left (show k < Encoding.height w n m from hh)).symm
  rw [gate_at h hu hj, he]
  exact ((RowLayout.plan w n m cap).gate_at (RowLayout.plan_valid w n m cap) h hu hj).symm

/-- The interval starts just after the seed and stops before `finish`. -/
theorem middle_range (cap : Nat) (lo : (layout w n m).size 1 ≤ i)
    (hi : i < (layout w n m).size (Encoding.height w n m + 1)) :
    (dag w n m).gate i = (RowLayout.dag w n m cap).gate i := by
  let a := layout w n m
  have h : a.inputs ≤ i := Nat.le_trans (Nat.le_add_right _ _) lo
  obtain ⟨ht, hu, hj, he⟩ := a.unpack (k := Encoding.height w n m + 1) h hi
  have hp : 0 < (i - a.inputs) / a.stride := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hlt := a.base_lt (Nat.lt_succ_of_le (Nat.le_of_eq hz)) hu hj
    rw [← he] at hlt
    exact Nat.not_lt_of_le lo hlt
  rw [he]
  exact middle cap hp (Nat.le_of_lt_succ ht) hu hj

end Gates

section Decode
variable {v : Nat} (w n m i : Expr v)

/-- Strip the input prefix and split off the local slot first, so each
    field needs only one copy of the variable patch size. -/
private def block := (i - Rows.inputs w n m) / Rows.patchSlots w n m

def layer := block w n m i / Rows.columns n
def lane := block w n m i % Rows.columns n
def pos := (i - Rows.inputs w n m) % Rows.patchSlots w n m
def base := i - pos w n m i

private theorem base_offset (a : Layers) (t u j : Nat) :
    a.base t u + j - a.inputs = (t*a.width + u)*slots a.height + j := by
  rw [Layers.base, Layers.stride, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc a.inputs,
    Nat.add_assoc a.inputs, Nat.add_sub_cancel_left]

variable (z : Nat) (x : Bank v) {t u j : Nat}
  (hi : i.eval z x = (layout (w.eval z x) (n.eval z x) (m.eval z x)).base t u + j)
  (hu : u < RowLayout.columns (n.eval z x))
  (hj : j < slots (RowLayout.wide (w.eval z x) (n.eval z x) (m.eval z x)))
include hi hu hj

theorem eval_fields :
    (layer w n m i).eval z x = t ∧ (lane w n m i).eval z x = u ∧
    (pos w n m i).eval z x = j ∧ (base w n m i).eval z x =
      (layout (w.eval z x) (n.eval z x) (m.eval z x)).base t u := by
  let r := i.eval z x - (Rows.inputs w n m).eval z x
  let c := (Rows.columns n).eval z x
  let s := (Rows.patchSlots w n m).eval z x
  change r / s / c = t ∧ r / s % c = u ∧ r % s = j ∧ i.eval z x - r % s = _
  have hr : r = (t*c + u)*s + j := by
    unfold r c s
    rw [Rows.eval_inputs, Rows.eval_columns, Rows.eval_patchSlots, hi]
    exact base_offset _ _ _ _
  have hs : j < s := by unfold s; rwa [Rows.eval_patchSlots]
  have hc : u < c := by unfold c; rwa [Rows.eval_columns]
  have pair : r / s = t*c + u ∧ r % s = j := by rw [hr]; exact lane_unpack _ hs
  obtain ⟨hl, hn⟩ := lane_unpack t hc
  rw [pair.1, pair.2, hi, Nat.add_sub_cancel]
  exact ⟨hl, hn, rfl, rfl⟩

theorem eval_layer : (layer w n m i).eval z x = t :=
  (eval_fields w n m i z x hi hu hj).1

theorem eval_lane : (lane w n m i).eval z x = u :=
  (eval_fields w n m i z x hi hu hj).2.1

theorem eval_pos : (pos w n m i).eval z x = j :=
  (eval_fields w n m i z x hi hu hj).2.2.1

theorem eval_base : (base w n m i).eval z x =
    (layout (w.eval z x) (n.eval z x) (m.eval z x)).base t u :=
  (eval_fields w n m i z x hi hu hj).2.2.2

end Decode

#print axioms valid
#print axioms inputs
#print axioms size
#print axioms input_gate
#print axioms gate_at
#print axioms seed_gate
#print axioms middle
#print axioms middle_range
#print axioms eval_fields
#print axioms eval_layer
#print axioms eval_lane
#print axioms eval_pos
#print axioms eval_base

end CCV.TreeCursor.Sheet
