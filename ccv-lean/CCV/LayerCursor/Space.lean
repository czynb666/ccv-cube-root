import CCV.LayerCursor.Execute

namespace CCV.LayerCursor
open IndexExpr Replay SeriesDag MuxCursor RowLayout Generator

def order (cap L : Nat) := Capacity.blocks cap * sizeBits L ^ 3
def depthConstant := 4097 * Encoded.depthFactor

theorem log_le (cap L : Nat) : sizeBits L ≤ order cap L := by
  have h := Nat.pow_le_pow_right (show 0 < sizeBits L from Nat.succ_pos _) (by decide : 1 ≤ 3)
  rw [Nat.pow_one] at h
  exact Nat.le_trans h (Nat.le_mul_of_pos_left _ (Capacity.blocks_pos cap))

theorem depth_le (w n m cap : Nat) :
    Encoded.depthBound w n m cap ≤ depthConstant * order cap (inputs w n m) := by
  have hd := Encoded.graph_depth w n m cap
  rw [Nat.mul_mul_mul_comm 4097] at hd
  exact hd

theorem all_depth (w n m cap : Nat) {i : Nat} (hi : i < (BooleanGraph.net w n m cap).size) :
    (BooleanGraph.net w n m cap).depth i ≤ depthConstant * order cap (inputs w n m) :=
  Nat.le_trans (Machine.depth_bound hi) (depth_le w n m cap)

namespace Machine

/-- `e` compares the parameter tape with the actual description length.
    The fixed packed family uses 6, including when `L = 0`. -/
def peakFactor (S : Shape) (a : Code) (e : Nat) := shortCost S a * e + 4 * depthConstant
def factor (S : Shape) (a : Code) (e : Nat) := 9 * peakFactor S a e + 16

variable {S : Shape} {a : Code} {z w n m cap e : Nat} {q : Port}

theorem work_le (S : Shape) (a : Code) (cap : Nat) (hlen : sizeBits z ≤ e * sizeBits (inputs w n m)) :
    work S a z (Encoded.depthBound w n m cap) ≤ peakFactor S a e * order cap (inputs w n m) := by
  have h := Nat.le_trans hlen (Nat.mul_le_mul_left e (log_le cap (inputs w n m)))
  rw [peakFactor, Nat.add_mul, Nat.mul_assoc (shortCost S a), Nat.mul_assoc 4]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ (depth_le w n m cap))

theorem workspace_le (S : Shape) (a : Code) (cap : Nat)
    (hlen : sizeBits z ≤ e * sizeBits (inputs w n m)) :
    9 * work S a z (Encoded.depthBound w n m cap) + 16 ≤ factor S a e * order cap (inputs w n m) := by
  have pos : 0 < order cap (inputs w n m) :=
    Nat.lt_of_lt_of_le (Nat.succ_pos _) (log_le cap _)
  rw [factor, Nat.add_mul, Nat.mul_assoc 9]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (work_le S a cap hlen)) (Nat.le_mul_of_pos_right _ pos)

theorem space (h : Represents S z w n m cap) (hs : Source S a z)
    (hlen : sizeBits z ≤ e * sizeBits (inputs w n m)) (xs : List Bool) (hq : q.Valid n) :
    let T := order cap (inputs w n m)
    let u := Readout.pin w n m cap q
    let init := start S a z q
    ∃ t, Run.iter (Boot.next (parameter z) xs) init t =
        some (.eval (final (gates S a) (word (width S a z) u) (bits h hs xs q))) ∧
      Run.peak (Boot.next (parameter z) xs) Boot.live init t ≤ peakFactor S a e * T ∧
      Boot.workspace (parameter z) xs init t ≤ factor S a e * T := by
  obtain ⟨t, ht, peak, bound⟩ := execution h hs xs hq
  exact ⟨t, ht, Nat.le_trans peak (work_le S a cap hlen),
    Nat.le_trans bound (workspace_le S a cap hlen)⟩

#print axioms all_depth
#print axioms work_le
#print axioms workspace_le
#print axioms space

end Machine
end CCV.LayerCursor
