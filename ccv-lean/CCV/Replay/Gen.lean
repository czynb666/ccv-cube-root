import CCV.Replay.GenCore
import CCV.Replay.GenFacts
import CCV.Replay.GenExample

namespace CCV.Replay.Gen

private def reconstruct (t : Tag) (left right : List Bool) : Gate :=
  match t with
  | .lit b => .lit b
  | .inp => .inp (num left)
  | .bin o => .bin o (num left) (num right)

private theorem reconstruct_gate {d : Dag} {w i : Nat} (hi : i < d.size)
    (hd : d.size ≤ 2 ^ w) (hx : d.inputs ≤ 2 ^ w) :
    reconstruct (d.gate i).tag ((d.gate i).out w (some false))
      ((d.gate i).out w (some true)) = d.gate i := by
  cases he : d.gate i with
  | lit => rfl
  | inp j =>
    have hj := Nat.lt_of_lt_of_le (d.inp_lt hi he) hx
    exact congrArg Gate.inp (num_word hj)
  | bin o l r =>
    obtain ⟨hl, hr⟩ := d.bin_lt_size hi he
    change Gate.bin o (num (word w l)) (num (word w r)) = _
    rw [num_word (Nat.lt_of_lt_of_le hl hd), num_word (Nat.lt_of_lt_of_le hr hd)]

/-- For a fixed machine, parameter tape and address width, no choice of
    budget or witnessing runs can alter a gate on the common valid prefix. -/
theorem Realizes.gate_unique {g : Gen} {p : List Bool} {d e : Dag} {w s t i : Nat}
    (a : g.Realizes p d w s) (b : g.Realizes p e w t)
    (hd : d.size ≤ 2 ^ w) (hx : d.inputs ≤ 2 ^ w)
    (he : e.size ≤ 2 ^ w) (hy : e.inputs ≤ 2 ^ w)
    (hi : i < d.size) (hj : i < e.size) : d.gate i = e.gate i := by
  have eq (q : Option Bool) : (d.gate i).tag = (e.gate i).tag ∧
      (d.gate i).out w q = (e.gate i).out w q :=
    Cfg.stopped.inj ((a i hi q).terminal_unique (b i hj q) rfl rfl)
  rw [← reconstruct_gate hi hd hx, ← reconstruct_gate hj he hy,
    (eq (some false)).1, (eq (some false)).2, (eq (some true)).2]

#print axioms Realizes.gate_unique

end CCV.Replay.Gen
