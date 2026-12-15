import CCV.MixedTensor.Stage

namespace CCV.MixedTensor

open CCV.Spin CCV.Spin.Coordinates CCV.Slots CCV.Slots.Mix CCV.MixedSeries CCV.Lift
open CCV.Series (Seq rs_congr)

variable {k L P g count t i : Nat} {hn : 3 ≤ k+1} {r D e : Rat}
    {nodes : List (Node (k+1))} {y : Nat → Data k} {z : Seq}

/-- Ordered systems determine exactly their in-bounds coordinates. -/
theorem agree {m n : Nat} {F : System Rat} {x : Seq} (h : Ordered m n F)
    (hz : Solution n F z) (hx : Solution n F x) (p : Nat) (hp : p < n) : z p = x p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    have linear : Series.mv n F.A z p = Series.mv n F.A x p := by
      apply rs_congr; intro j hj
      by_cases ne : F.A p j = 0
      · rw [ne, Rat.zero_mul, Rat.zero_mul]
      · rw [ih j (h.linear p hp j hj ne) hj]
    have quad : bil n F z z p = bil n F x x p := by
      apply rs_congr; intro j hj
      apply rs_congr; intro l hl
      by_cases ne : F.Q p j l = 0
      · rw [ne, Rat.zero_mul, Rat.zero_mul]
      · have e := h.quad p hp j hj l hl ne
        have ej : level m j < level m p := by rw [← e]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
        have el : level m l < level m p := by rw [← e]; exact Nat.lt_add_of_pos_left (Nat.succ_pos _)
        rw [ih j (level_lt ej) hj, ih l (level_lt el) hl]
    rw [hz p hp, hx p hp, linear, quad]

/-- Recover the scalar and the k stored entries, without a dependent coordinate. -/
def readData (P k : Nat) (z : Seq) (t i : Nat) : Data k :=
  (z (start P k t i + 0), fun j => z (start P k t i + (j.val+1)))

theorem readData_eq (a : Nat → Table L k) (hp : count ≤ P)
    (hz : ∀ p, p < L*(P*(k+1)) → z p = flat P count a p) (ht : t < L) (hi : i < count) :
    readData P k z t i = a i ⟨t+1, Nat.succ_lt_succ ht⟩ := by
  have h (c : Nat) (hc : c < k+1) : z (start P k t i + c) = coord ((a i).coeff (t+1)) c :=
    (hz _ (address_lt (Nat.lt_of_lt_of_le hi hp) ht hc)).trans (flat_at a hi hp hc)
  refine Eq.trans (b := encode ((a i).coeff (t+1))) ?_ ?_
  · refine Prod.ext (h 0 (Nat.succ_pos k)) (funext fun j => ?_)
    have e := h (j.val+1) (Nat.succ_lt_succ j.isLt)
    rw [coord, dite_eq_left j.isLt] at e
    exact e
  · rw [Table.coeff_in _ ht, encode_decode]

/-- Restore the frozen constant at genuine rows; absent rows have zero
    constant as well as zero increments, just as in `Mix.sweep`. -/
def rebuild (L P count : Nat) (y : Nat → Data k) (z : Seq) (i : Nat) : Table L k :=
  if i < count then fun b => match b.val with
    | 0 => y i
    | t+1 => readData P k z t i
  else fun _ => encode (scalar 0)

theorem rebuild_eq (htop : Topo nodes) (hp : nodes.length ≤ P)
    (hz : ∀ p, p < L*(P*(k+1)) → z p = flat P nodes.length (tables hn r nodes y L) p) :
    rebuild L P nodes.length y z = tables hn r nodes y L := by
  funext i
  by_cases hi : i < nodes.length
  · rw [rebuild, ite_eq_left hi]
    funext b
    rcases b with ⟨_ | t, hb⟩
    · have h := saved hn r y L htop hi
      rw [Table.coeff_in _ (Nat.zero_le _)] at h
      have e := congrArg encode h.symm
      rw [encode_decode, encode_decode] at e
      exact e
    · exact readData_eq _ hp hz (Nat.lt_of_succ_lt_succ hb) hi
  · rw [rebuild, ite_eq_right hi, tables, sweep, dite_eq_right hi]

def update (L g P count : Nat) (y : Nat → Data k) (z : Seq) : Nat → Data k :=
  fun i => (rebuild L P count y z i).next g

theorem update_eq (htop : Topo nodes) (hp : nodes.length ≤ P)
    (hz : ∀ p, p < L*(P*(k+1)) → z p = flat P nodes.length (tables hn r nodes y L) p) :
    update L g P nodes.length y z = advance hn r nodes y L g := by
  funext i
  rw [update, rebuild_eq htop hp hz, advance]

theorem update_solution (H : Stage hn r nodes y L g D e) (hP : 0 < P) (hp : nodes.length ≤ P)
    (hz : Solution (L*(P*(k+1))) (system hn r nodes y P) z) :
    update L g P nodes.length y z = advance hn r nodes y L g := by
  obtain ⟨ho, hx⟩ := stage H hP hp
  exact update_eq H.topo hp (agree ho hz hx)

#print axioms agree
#print axioms readData_eq
#print axioms rebuild_eq
#print axioms update_eq
#print axioms update_solution

end CCV.MixedTensor
