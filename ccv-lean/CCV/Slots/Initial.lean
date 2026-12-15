import CCV.Slots.Relative

namespace CCV.Slots.Mix

open CCV.Ball CCV.Spin CCV.Lift
open CCV.Spin.Coordinates (Data decode encode)

variable {m L g : Nat} {D e : Rat} {hn : 3 ≤ m+1} {rs : List (Node (m+1))}

def base (hn : 3 ≤ m+1) (rs : List (Node (m+1))) (i : Nat) : Data m :=
  (read (Coordinates.arithmetic hn 1) rs i).getD (encode (scalar 0))

def initial (hn : 3 ≤ m+1) (rs : List (Node (m+1))) (g : Nat) (i : Nat) : Data m :=
  encode (Grid.rounded g (decode (base hn rs i)))

theorem base_eq (hn : 3 ≤ m+1) (ht : Topo rs) {i : Nat} (hi : i < rs.length) :
    decode (base hn rs i) = exactAt hn 1 rs i := by
  have h := Coordinates.rows hn 1 ht i
  rw [read_exact hn 1 ht hi] at h
  unfold base
  cases he : read (Coordinates.arithmetic hn 1) rs i with
  | none => rw [he] at h; contradiction
  | some u => rw [he] at h; exact Option.some.inj h

theorem initial_rounded (p : Budget rs.length L m g D e) (ht : Topo rs)
    (hx : Spectra hn 1 rs D) {i : Nat} (hi : i < rs.length) :
    Rounded (rep hn) D g (initial hn rs g i) (exactAt hn 1 rs i) := by
  have hc : Centered (exactAt hn 1 rs i) := by
    rw [← base_eq hn ht hi]; exact Coordinates.centered _
  have hs : Sandwich 1 ((rep hn).op (exactAt hn 1 rs i)) ((rep hn).op (exactAt hn 1 rs i)) := by
    intro u; grind
  have htau := Rat.le_of_lt (reciprocal_pos (Rat.natCast_pos.mpr p.grid))
  have hnear : Near (delta m g) ((rep hn).op (decode (initial hn rs g i)))
      ((rep hn).op (exactAt hn 1 rs i)) := by
    rw [initial, Coordinates.recover (Grid.rounded_centered ..), base_eq hn ht hi]
    apply (Grid.rounding (rep hn) _ p.dim p.grid hc).with_tail htau htau
    intro u; grind
  have hl := hs.endpoint_lower p.pos (by decide +kernel) (hx i hi).1
  have hu := hs.endpoint_upper p.pos (by decide +kernel) (hx i hi).2
  exact ⟨hnear, hl, hnear.rounded_lower p.pos p.small hl, hnear.rounded_upper p.scale p.small hu⟩

theorem initial_residual (p : Budget rs.length L m g D e) (ht : Topo rs) (hv : Legal rs)
    (hx : Spectra hn 1 rs D) : Residual hn 1 rs (initial hn rs g) (charge m g D) := by
  intro i q hq
  have hi := (List.getElem?_eq_some_iff.mp hq).1
  have ch := raw_change hn p.pos 1 q (hv i q hq) (initial hn rs g) (exactAt hn 1 rs)
    (fun j hj => initial_rounded p ht hx (Nat.lt_trans (ht i q hq j hj) hi))
  have htau := Rat.le_of_lt (reciprocal_pos (Rat.natCast_pos.mpr p.grid))
  have hr : Err 0 (diff ((rep hn).op (exactAt hn 1 rs i))
      ((rep hn).op (point hn 1 q (exactAt hn 1 rs)))) := by
    rw [exact_eq hn 1 ht hq]; apply err_sub_iff_near.mpr; intro u; grind
  have he := (ch.residual_step p.scale htau p.small (initial_rounded p ht hx hi).near hr).2
  rw [Rat.zero_add] at he
  exact err_sub_iff_near.mp he

#print axioms base_eq
#print axioms initial_rounded
#print axioms initial_residual

end CCV.Slots.Mix
